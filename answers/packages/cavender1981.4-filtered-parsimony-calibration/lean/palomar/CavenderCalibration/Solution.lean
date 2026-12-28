import CavenderCalibration.Main

noncomputable section
open scoped BigOperators
namespace CavenderCalibrationChallenge
open CavenderCalibration

theorem site_nonneg {m : Params} (h : Valid m) (x : Pattern) :
    0 ≤ siteProb m x := by
  exact CavenderCalibration.site_nonneg (m := m) h x

theorem site_total (m : Params) : (∑ x : Pattern, siteProb m x) = 1 := by
  exact CavenderCalibration.site_total m

theorem site_corner_expansion (m : Params) (x : Pattern) :
    siteProb m x = ∑ z : Corner, cornerWeight m z * siteProb (cornerParams m z) x := by
  exact CavenderCalibration.site_corner_expansion m x

theorem three_wrong_le_variable {m : Params} (h : Valid m) :
    3 * wrongMass m ≤ variableMass m := by
  exact CavenderCalibration.three_wrong_le_variable (m := m) h

theorem law_total (s : Site) : (∑ x : Pattern, law s x) = 1 := by
  exact CavenderCalibration.law_total s

theorem wrong_rate_le_third (s : Site) : wrongRate s ≤ 1 / 3 := by
  exact CavenderCalibration.wrong_rate_le_third s

theorem adaptive_binomial_domination {n : ℕ} (E : Experiment n) (k : ℕ) :
    countTail E k ≤ binTail n k := by
  exact CavenderCalibration.adaptive_binomial_domination (n := n) E k

theorem bin_tail_diagonal (n : ℕ) : binTail n n = (1 / 3 : ℝ) ^ n := by
  exact CavenderCalibration.bin_tail_diagonal n

theorem count_wrong_eq (xs : List Pattern) :
    count wrongPattern xs = count supportA xs + count supportB xs := by
  exact CavenderCalibration.count_wrong_eq xs

theorem parsimony_vote_identities (xs : List Pattern) :
    totalScore parsimonyTrue xs + count supportTrue xs =
      totalScore parsimonyA xs + count supportA xs ∧
    totalScore parsimonyTrue xs + count supportTrue xs =
      totalScore parsimonyB xs + count supportB xs := by
  exact CavenderCalibration.parsimony_vote_identities xs

theorem selected_error_iff_votes (xs : List Pattern) (k : ℕ) :
    selectedError xs k ↔
      (count supportTrue xs + k ≤ count supportA xs ∧
        count supportB xs + k ≤ count supportA xs) ∨
      (count supportTrue xs + k ≤ count supportB xs ∧
        count supportA xs + k ≤ count supportB xs) := by
  exact CavenderCalibration.selected_error_iff_votes xs k

theorem selected_error_le_wrong (xs : List Pattern) (k : ℕ)
    (h : selectedError xs k) : k ≤ count wrongPattern xs := by
  exact CavenderCalibration.selected_error_le_wrong xs k h

theorem selected_error_bound {n : ℕ} (E : Experiment n) (k : ℕ) :
    errorProbability E k ≤ binTail n k := by
  exact CavenderCalibration.selected_error_bound (n := n) E k

theorem selected_error_attainment (n k : ℕ) :
    errorProbability (worstExperiment n) k = binTail n k := by
  exact CavenderCalibration.selected_error_attainment n k

theorem sharp_selected_error_size (n k : ℕ) :
    IsGreatest {z : ℝ | ∃ E : Experiment n, z = errorProbability E k} (binTail n k) := by
  exact CavenderCalibration.sharp_selected_error_size n k

theorem repeated_error (n : ℕ) (hn : 0 < n) : repeatedError n n = 1 / 3 := by
  exact CavenderCalibration.repeated_error n hn

end CavenderCalibrationChallenge
