import QRInconsistency.Main

namespace QRInconsistencyChallenge

open QRInconsistency
open scoped BigOperators Topology

theorem profile_identities (x y z : ℝ) :
    massMiddle x y z - massRare x y z = x * y * z * (1 - y ^ 2) / 6 ∧
    massSecond x y z - massMiddle x y z = y * z * (1 - x) / 3 ∧
    massSide x y z - massMiddle x y z =
      x * (2 * (1 - z) + z * (1 - y) ^ 2 * (y + 2)) / 6 ∧
    massLeading x y z - massSide x y z = (1 - x) * (1 - 2 * y * z / 3) ∧
    massLeading x y z - massSecond x y z =
      (1 - x) * (1 - y * z) +
        x * (2 * (1 - z) + z * (1 - y) ^ 2 * (y + 2)) / 6 := by
  exact QRInconsistency.profile_identities x y z

theorem positive_profile (x y z : ℝ)
    (hx : 0 < x ∧ x < 1) (hy : 0 < y ∧ y < 1) (hz : 0 < z ∧ z < 1) :
    0 < massRare x y z ∧
      massRare x y z < massMiddle x y z ∧
      massMiddle x y z < massSecond x y z ∧
      massMiddle x y z < massSide x y z ∧
      massSecond x y z < massLeading x y z ∧
      massSide x y z < massLeading x y z := by
  exact QRInconsistency.positive_profile x y z hx hy hz

theorem law_normalizes (x y z : ℝ) : ∑ i : Fin 15, balancedLaw x y z i = 1 := by
  exact QRInconsistency.law_normalizes x y z

theorem profileGap_pos (x y z : ℝ)
    (hx : 0 < x ∧ x < 1) (hy : 0 < y ∧ y < 1) (hz : 0 < z ∧ z < 1) :
    0 < profileGap x y z := by
  exact QRInconsistency.profileGap_pos x y z hx hy hz

theorem cross_ge_within (a b c d : ℝ) : within a b c d ≤ cross a b c d := by
  exact QRInconsistency.cross_ge_within a b c d

theorem gap_plus (common weight u v a b c d : ℝ) :
    caterpillarPlus common weight u v a b c d -
        balancedLocal common weight u v a b c d =
      offset weight u v a b c d + contrast u v a b c d / 2 := by
  exact QRInconsistency.gap_plus common weight u v a b c d

theorem gap_minus (common weight u v a b c d : ℝ) :
    caterpillarMinus common weight u v a b c d -
        balancedLocal common weight u v a b c d =
      offset weight u v a b c d - contrast u v a b c d / 2 := by
  exact QRInconsistency.gap_minus common weight u v a b c d

theorem minimum_gap (common weight u v a b c d : ℝ) :
    min (caterpillarPlus common weight u v a b c d)
        (caterpillarMinus common weight u v a b c d) -
        balancedLocal common weight u v a b c d =
      offset weight u v a b c d - |contrast u v a b c d| / 2 := by
  exact QRInconsistency.minimum_gap common weight u v a b c d

theorem cone_iff_wrong (common u v a b c d : ℝ) :
    cone u v a b c d ↔
      caterpillarPlus common 1 u v a b c d < balancedLocal common 1 u v a b c d ∨
      caterpillarMinus common 1 u v a b c d < balancedLocal common 1 u v a b c d := by
  exact QRInconsistency.cone_iff_wrong common u v a b c d

theorem full_score_wrong (f : QuintetVector) (hf : ValidOrder f) :
    cone (f 1) (f 2) (f 4) (f 11) (f 5) (f 8) ↔
      plusScore f 1 < balancedScore f 1 ∨ minusScore f 1 < balancedScore f 1 := by
  exact QRInconsistency.full_score_wrong f hf

theorem full_weighted_wrong (f : QuintetVector) (weight : ℝ)
    (hf : ValidOrder f) (hw : 1 ≤ weight)
    (hc : cone (f 1) (f 2) (f 4) (f 11) (f 5) (f 8)) :
    plusScore f weight < balancedScore f weight ∨
      minusScore f weight < balancedScore f weight := by
  exact QRInconsistency.full_weighted_wrong f weight hf hw hc

theorem six_cones_cover (f : QuintetVector) (hne : f 4 ≠ f 11) :
    ∃ k : Fin 6, ConeEvent (fun i => f (middlePermutation k i)) := by
  exact QRInconsistency.six_cones_cover f hne

theorem final_draw_gap (p : QuintetVector) (hp : ∀ i, 0 ≤ p i)
    (hpsum : ∑ i, p i = 1) {q : ℝ} (ha : p 4 = q) (hb : p 11 = q)
    (hq : q ≤ 1 / 3) (a b : ℝ) :
    2 * q ≤ ∑ i : Fin 15, p i * indicator
      (a + (if i = 4 then 1 else 0) ≠ b + (if i = 11 then 1 else 0)) := by
  exact QRInconsistency.final_draw_gap p hp hpsum ha hb hq a b

theorem finite_cone_mass (p : QuintetVector) (hp : ∀ i, 0 ≤ p i)
    (hpsum : ∑ i, p i = 1) {q : ℝ} (hm : MiddleMass p q)
    (hq : q ≤ 1 / 3) (n : ℕ) :
    q / 3 ≤ probability p (n + 1) (fun w => ConeEvent (empirical (n + 1) w)) := by
  exact QRInconsistency.finite_cone_mass p hp hpsum hm hq n

theorem total_squared_error (p : QuintetVector) (hpsum : ∑ i, p i = 1) (n : ℕ) :
    expectation p n (squaredError p n) =
      (n : ℝ) * (1 - ∑ i : Fin 15, (p i) ^ 2) := by
  exact QRInconsistency.total_squared_error p hpsum n

theorem finite_order_concentration (p : QuintetVector) (hp : ∀ i, 0 ≤ p i)
    (hpsum : ∑ i, p i = 1) {g : ℝ} (hg : 0 < g) (hgap : LevelGap p g)
    (n : ℕ) (hn : 0 < n) :
    probability p n (fun w => ¬ValidOrder (empirical n w)) ≤ 4 / ((n : ℝ) * g ^ 2) := by
  exact QRInconsistency.finite_order_concentration p hp hpsum hg hgap n hn

theorem balanced_failure_bound (x y z weight : ℝ)
    (hx : 0 < x ∧ x < 1) (hy : 0 < y ∧ y < 1) (hz : 0 < z ∧ z < 1)
    (hw : 1 ≤ weight) (n : ℕ) :
    massMiddle x y z / 3 - 4 / (((n + 1 : ℕ) : ℝ) * profileGap x y z ^ 2) ≤
      probability (balancedLaw x y z) (n + 1)
        (fun w => StrictWrong weight (empirical (n + 1) w)) := by
  exact QRInconsistency.balanced_failure_bound x y z weight hx hy hz hw n

theorem balanced_positive_error (x y z weight : ℝ)
    (hx : 0 < x ∧ x < 1) (hy : 0 < y ∧ y < 1) (hz : 0 < z ∧ z < 1)
    (hw : 1 ≤ weight) (n : ℕ)
    (hn : 24 ≤ (((n + 1 : ℕ) : ℝ) * profileGap x y z ^ 2) * massMiddle x y z) :
    massMiddle x y z / 6 ≤ probability (balancedLaw x y z) (n + 1)
      (fun w => StrictWrong weight (empirical (n + 1) w)) := by
  exact QRInconsistency.balanced_positive_error x y z weight hx hy hz hw n hn

theorem balanced_eventual_error (x y z weight : ℝ)
    (hx : 0 < x ∧ x < 1) (hy : 0 < y ∧ y < 1) (hz : 0 < z ∧ z < 1)
    (hw : 1 ≤ weight) :
    0 < massMiddle x y z / 6 ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      massMiddle x y z / 6 ≤ probability (balancedLaw x y z) (n + 1)
        (fun w => StrictWrong weight (empirical (n + 1) w)) := by
  exact QRInconsistency.balanced_eventual_error x y z weight hx hy hz hw

theorem balanced_not_tendsto_zero (x y z weight : ℝ)
    (hx : 0 < x ∧ x < 1) (hy : 0 < y ∧ y < 1) (hz : 0 < z ∧ z < 1)
    (hw : 1 ≤ weight) :
    ¬Filter.Tendsto (fun n : ℕ => probability (balancedLaw x y z) (n + 1)
      (fun w => StrictWrong weight (empirical (n + 1) w))) Filter.atTop (nhds 0) := by
  exact QRInconsistency.balanced_not_tendsto_zero x y z weight hx hy hz hw

theorem strict_witness_excludes_minimizer {ι : Type*} (score : ι → ℝ)
    (truth witness chosen : ι) (hw : score witness < score truth)
    (hm : ∀ i, score chosen ≤ score i) : chosen ≠ truth := by
  exact QRInconsistency.strict_witness_excludes_minimizer score truth witness chosen hw hm

theorem ratio_gt_six (x y z : ℝ)
    (hx : 0 < x ∧ x < 1) (hy : 0 < y ∧ y < 1) (hz : 0 < z ∧ z < 1) :
    6 < riskRatio x y z := by
  exact QRInconsistency.ratio_gt_six x y z hx hy hz

theorem ratio_family (t : ℝ) (ht : 0 < t) :
    0 < 1 / (t + 1) ∧ 1 / (t + 1) < 1 ∧
      riskRatio (1 / (t + 1)) (1 / 2) (1 / 2) = 6 + 80 * t / 17 := by
  exact QRInconsistency.ratio_family t ht

end QRInconsistencyChallenge
