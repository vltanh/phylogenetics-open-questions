import MultisampleAnomaly.Counts

namespace MultisampleAnomalyChallenge
open MultisampleAnomaly

theorem generated_polynomials :
    samePoly (scorePoly oneSample .ab) oneAB ∧
    samePoly (scorePoly oneSample .bc) oneWrong ∧
    samePoly (scorePoly oneSample .ac) oneWrong ∧
    samePoly (scorePoly twoSample .ab) twoAB ∧
    samePoly (scorePoly twoSample .bc) twoBC ∧
    samePoly (scorePoly twoSample .ac) twoAC ∧
    samePoly (totalWeight oneSample) [([],1)] ∧
    samePoly (totalWeight twoSample) [([],1)] := by
  exact MultisampleAnomaly.generated_polynomials

theorem one_sample_consistent (a x : ℝ) (hx : x < 1) :
    UniqueMinimum oneSample a x .ab := by
  exact MultisampleAnomaly.one_sample_consistent a x hx

theorem two_sample_scores (a x : ℝ) :
    score twoSample a x .ab = 2*x/3 + a*(x/3+x^3/6) ∧
    score twoSample a x .bc = 1-x/3 + a*(x/6-x^3/18) ∧
    score twoSample a x .ac = 1-x/3 + a*(2/3-x/6) := by
  exact MultisampleAnomaly.two_sample_scores a x

theorem exact_contrasts (a x : ℝ) :
    score twoSample a x .ab - score twoSample a x .bc = gap a x ∧
    score twoSample a x .ac - score twoSample a x .ab =
      (1-x)*(1+a*(x^2+x+4)/6) := by
  exact MultisampleAnomaly.exact_contrasts a x

theorem two_sample_anomaly_iff (a x : ℝ) (ha : 0 ≤ a)
    (hx : 0 < x ∧ x < 1) :
    StrictAnomaly twoSample a x ↔ 0 < gap a x := by
  exact MultisampleAnomaly.two_sample_anomaly_iff a x ha hx

theorem phase_classification (a x : ℝ) (ha : 0 ≤ a)
    (hx : 0 < x ∧ x < 1) :
    (0 < gap a x → UniqueMinimum twoSample a x .bc) ∧
    (gap a x < 0 → UniqueMinimum twoSample a x .ab) ∧
    (gap a x = 0 →
      score twoSample a x .ab = score twoSample a x .bc ∧
      score twoSample a x .ab < score twoSample a x .ac) := by
  exact MultisampleAnomaly.phase_classification a x ha hx

theorem threshold_inequality (a x : ℝ) (hx : 0 < x) :
    0 < gap a x ↔ 18*(1-x)/(x*(3+4*x^2)) < a := by
  exact MultisampleAnomaly.threshold_inequality a x hx

theorem unique_two_copy_threshold (a : ℝ) (ha : 0 < a) :
    ∃! r : ℝ, 0 < r ∧ r < 1 ∧ gap a r = 0 := by
  exact MultisampleAnomaly.unique_two_copy_threshold a ha

theorem gap_increases_with_survival (a b x : ℝ) (hab : a < b) (hx : 0 < x) :
    gap a x < gap b x := by
  exact MultisampleAnomaly.gap_increases_with_survival a b x hab hx

theorem rational_witness :
    UniqueMinimum oneSample (1/2) (9/10) .ab ∧
    UniqueMinimum twoSample (1/2) (9/10) .bc ∧
    score twoSample (1/2) (9/10) .ab = 3243/4000 ∧
    score twoSample (1/2) (9/10) .bc = 3019/4000 ∧
    score twoSample (1/2) (9/10) .ac = 23/24 ∧
    gap (1/2) (9/10) = 7/125 := by
  exact MultisampleAnomaly.rational_witness

theorem complement_is_depth (i : ℕ) (t : Tree) (h : occurrences i t = 1) :
    complementPieces i t = totalDepth i t := by
  exact MultisampleAnomaly.complement_is_depth i t h

theorem root_cherry_recurrence (k : ℕ) :
    (((k:ℝ)+4)*((k:ℝ)+3)/2) * (2/(3*((k:ℝ)+3))) =
      1 + (((k:ℝ)+2)*((k:ℝ)+1)/2) * (2/(3*((k:ℝ)+2))) := by
  exact MultisampleAnomaly.root_cherry_recurrence k

theorem singleton_survival_step (n k : ℝ) (hn : 1 < n) :
    (k*(k-1)/(n*(n-1))) * ((n-1)/(n+1)) = k*(k-1)/((n+1)*n) := by
  exact MultisampleAnomaly.singleton_survival_step n k hn

theorem state_gap_step_positive (n k : ℕ) (hn : 2 ≤ n) :
    0 < stateGap n (k+2) - stateGap n (k+1) := by
  exact MultisampleAnomaly.state_gap_step_positive n k hn

theorem boundary_step (k : ℕ) :
    boundaryGap (k+1) - boundaryGap k =
      2*(3*(k:ℝ)^2+14*(k:ℝ)+14) /
        (3*((k:ℝ)+2)*((k:ℝ)+3)*((k:ℝ)+4)) := by
  exact MultisampleAnomaly.boundary_step k

theorem weighted_boundary_positive {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (k : ι → ℕ) (hw : ∀ i, 0 ≤ w i)
    (hpos : ∃ i, 0 < w i ∧ 0 < k i) :
    0 < ∑ i, w i * boundaryGap (k i) := by
  exact MultisampleAnomaly.weighted_boundary_positive w k hw hpos

theorem general_gap_boundary (r : ℕ) :
    generalGap (r+2) 1 1 = boundaryGap (r+1) := by
  exact MultisampleAnomaly.general_gap_boundary r

theorem arbitrary_samples_anomalous (r : ℕ) :
    ∃ a x : ℝ, 0 < a ∧ a < 1 ∧ 0 < x ∧ x < 1 ∧
      0 < generalGap (r+2) a x := by
  exact MultisampleAnomaly.arbitrary_samples_anomalous r

end MultisampleAnomalyChallenge
