import CladeHistories.Main

namespace CladeHistoriesChallenge
open CladeHistories
open scoped BigOperators

theorem balanced4_extra : ∀ h : Counts, historyScoreSum .balanced4 false h = 0 := by
  exact CladeHistories.balanced4_extra

theorem caterpillar4_extra : ∀ h : Counts, historyScoreSum .caterpillar4 false h = 0 := by
  exact CladeHistories.caterpillar4_extra

theorem balanced5_extra_one : ∀ h : Counts, historyScoreSum .balanced5 false h = 0 := by
  exact CladeHistories.balanced5_extra_one

theorem balanced5_extra_two : ∀ h : Counts, historyScoreSum .balanced5 true h = 0 := by
  exact CladeHistories.balanced5_extra_two

theorem pseudocaterpillar5_extra : ∀ h : Counts, historyScoreSum .pseudocaterpillar5 false h = 0 := by
  exact CladeHistories.pseudocaterpillar5_extra

theorem caterpillar5_extra : ∀ h : Counts, historyScoreSum .caterpillar5 false h = 0 := by
  exact CladeHistories.caterpillar5_extra

theorem all_extra_means (s : Shape) (second : Bool) (h : Counts) :
    historyMean s second h = 0 := by
  exact CladeHistories.all_extra_means s second h

theorem arbitrary_history_mixture (s : Shape) (second : Bool) (w : Counts → ℚ) :
    ∑ h : Counts, w h * historyMean s second h = 0 := by
  exact CladeHistories.arbitrary_history_mixture s second w

theorem score_frequency_bridge : ∀ (s : Shape) (second : Bool) (h : Counts),
    historyMean s second h =
      ((extraTerms s second).map fun q => (q.1 : ℚ) * cladeFrequency s h q.2).sum := by
  exact CladeHistories.score_frequency_bridge

theorem rate_strictMono : StrictMono rate := by
  exact CladeHistories.rate_strictMono

theorem rate_choose (n : ℕ) : rate n = (n + 1).choose 2 := by
  exact CladeHistories.rate_choose n

theorem countCoefficient_diagonal_ne_zero (k j : ℕ) (hj : j ≤ k) :
    countCoefficient k j j ≠ 0 := by
  exact CladeHistories.countCoefficient_diagonal_ne_zero k j hj

theorem countPolynomial_coefficient (k j i : ℕ) (hi : i ≤ k) :
    (countPolynomial k j).coeff (rate i) =
      if j ≤ i then countCoefficient k j i else 0 := by
  exact CladeHistories.countPolynomial_coefficient k j i hi

theorem count_polynomials_independent (k : ℕ) (a : Fin (k + 1) → ℚ)
    (hz : ∑ j : Fin (k + 1), Polynomial.C (a j) * countPolynomial k j.val = 0) :
    ∀ j, a j = 0 := by
  exact CladeHistories.count_polynomials_independent k a hz

theorem count_kernel_separates (k : ℕ) (a : Fin (k + 1) → ℚ)
    (h : ∀ x : ℚ, ∑ j : Fin (k + 1), (countPolynomial k j.val).eval x * a j = 0) :
    ∀ j, a j = 0 := by
  exact CladeHistories.count_kernel_separates k a h

theorem count_kernel_separates_open (k : ℕ) (a : Fin (k + 1) → ℚ)
    (h : ∀ x : ℚ, 0 < x → x < 1 →
      ∑ j : Fin (k + 1), (countPolynomial k j.val).eval x * a j = 0) :
    ∀ j, a j = 0 := by
  exact CladeHistories.count_kernel_separates_open k a h

theorem protocol_zero_iff (p : Protocol) :
    (∀ x : ℕ → ℚ, p.value x = 0) ↔ p.leavesZero := by
  exact CladeHistories.protocol_zero_iff p

theorem protocol_open_zero_iff (p : Protocol) :
    (∀ x : ℕ → ℚ, (∀ i, 0 < x i ∧ x i < 1) → p.value x = 0) ↔ p.leavesZero := by
  exact CladeHistories.protocol_open_zero_iff p

theorem pair_root_probability (b : ℕ) :
    pairRoot (b + 1) = 2 / (3 * ((b : ℚ) + 2)) := by
  exact CladeHistories.pair_root_probability b

theorem triple_root_probability (b : ℕ) :
    tripleRoot (b + 1) = 1 / (((b : ℚ) + 2) * ((b : ℚ) + 3)) := by
  exact CladeHistories.triple_root_probability b

theorem stem_conditioning_table (m : ℕ) (theta alpha beta : ℚ)
    (hmass : theta + 3 * alpha + 3 * beta = 1) :
    cladeContrasts (stemCladeMean m theta alpha beta) = fanContrasts m 1 theta := by
  exact CladeHistories.stem_conditioning_table m theta alpha beta hmass

theorem entrance_conditioning_table (u v : ℚ) (background h : Fin 6 → ℚ)
    (hbg : background 0 = background 1 ∧ background 2 = background 3 ∧
      background 4 = background 5) :
    cladeContrasts (entranceClades u v background h) =
      fun i => (u - v) * cladeContrasts h i := by
  exact CladeHistories.entrance_conditioning_table u v background h hbg

theorem fan_conditioning_bridge (m : ℕ) (theta alpha beta u v : ℚ)
    (background : Fin 6 → ℚ)
    (hmass : theta + 3 * alpha + 3 * beta = 1)
    (hbg : background 0 = background 1 ∧ background 2 = background 3 ∧
      background 4 = background 5) :
    cladeContrasts (entranceClades u v background (stemCladeMean m theta alpha beta)) =
      fanContrasts m (u - v) theta := by
  exact CladeHistories.fan_conditioning_bridge m theta alpha beta u v background hmass hbg

theorem fan_closed_form (b : ℕ) (delta theta : ℚ) :
    fanContrasts (b + 1) delta theta =
      ![delta * (2/3 + ((b : ℚ) + 1) * theta / (3 * ((b : ℚ) + 3))),
        delta * (1/3 - ((b : ℚ) + 1) * theta / (3 * ((b : ℚ) + 3))),
        delta * theta * (2 * (b : ℚ) + 1) / (3 * ((b : ℚ) + 2) * ((b : ℚ) + 3))] := by
  exact CladeHistories.fan_closed_form b delta theta

theorem fan_linear_invariant (b : ℕ) (delta theta : ℚ) :
    (2 * (b : ℚ) + 1) *
        (fanContrasts (b + 1) delta theta 0 - 2 * fanContrasts (b + 1) delta theta 1) -
      3 * ((b : ℚ) + 1) * ((b : ℚ) + 2) * fanContrasts (b + 1) delta theta 2 = 0 := by
  exact CladeHistories.fan_linear_invariant b delta theta

theorem fan_asymmetry_recovery (m : ℕ) (delta theta : ℚ) :
    fanContrasts m delta theta 0 + fanContrasts m delta theta 1 = delta := by
  exact CladeHistories.fan_asymmetry_recovery m delta theta

theorem fan_survival_recovery (b : ℕ) (delta theta : ℚ) :
    3 * ((b : ℚ) + 2) * ((b : ℚ) + 3) * fanContrasts (b + 1) delta theta 2 =
      (2 * (b : ℚ) + 1) * delta * theta := by
  exact CladeHistories.fan_survival_recovery b delta theta

theorem fan_identifies_parameters (b : ℕ) (delta theta delta' theta' : ℚ)
    (hdelta : delta ≠ 0)
    (heq : fanContrasts (b + 1) delta theta = fanContrasts (b + 1) delta' theta') :
    delta = delta' ∧ theta = theta' := by
  exact CladeHistories.fan_identifies_parameters b delta theta delta' theta' hdelta heq

theorem fan_all_linear_relations (b : ℕ) (a c d : ℚ) :
    (∀ delta theta : ℚ,
      a * fanContrasts (b + 1) delta theta 0 +
      c * fanContrasts (b + 1) delta theta 1 +
      d * fanContrasts (b + 1) delta theta 2 = 0) ↔
      c = -2 * a ∧ (2 * (b : ℚ) + 1) * d = -3 * ((b : ℚ) + 1) * ((b : ℚ) + 2) * a := by
  exact CladeHistories.fan_all_linear_relations b a c d

theorem balanced_four_fan (delta theta : ℚ) :
    fanContrasts 0 delta theta 0 - 2 * fanContrasts 0 delta theta 1 = 0 := by
  exact CladeHistories.balanced_four_fan delta theta

end CladeHistoriesChallenge
