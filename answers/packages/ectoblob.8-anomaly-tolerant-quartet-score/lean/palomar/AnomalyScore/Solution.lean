import AnomalyScore.Main

/-! Exact Challenge statements proved from the draft library. Not compiled in this task. -/

namespace AnomalyScoreChallenge

open AnomalyScore
open scoped BigOperators

variable {A B : Type*} [Fintype A] [Fintype B]
attribute [local instance] Classical.propDecidable

theorem centered_square_gap {p q : ℝ} (h : p + 2 * q = 1) :
    centeredSquare p - centeredSquare q = 3 * (p - q) ^ 2 := by
  exact AnomalyScore.centered_square_gap h

theorem quadratic_characterization (A B C : ℝ) :
    UniversalCut (quadratic A B C) ↔ 0 < A ∧ B = -(2 / 3 : ℝ) * A := by
  exact AnomalyScore.quadratic_characterization A B C

theorem graft_isTreeMetric {d : A ⊕ B → A ⊕ B → ℝ} (hd : IsTreeMetric d)
    (a : A) (b : B) : IsTreeMetric (graftDist d a b) := by
  exact AnomalyScore.graft_isTreeMetric hd a b

theorem graft_sum_identity (W : BridgeWeights A B) {d : A ⊕ B → A ⊕ B → ℝ}
    (hd : IsTreeMetric d) :
    (∑ a : A, ∑ b : B, score W (graftDist d a b)) =
      (Fintype.card A : ℝ) * (Fintype.card B : ℝ) *
        (score W d + crossMaximum W - crossScore W d) := by
  exact AnomalyScore.graft_sum_identity W hd

theorem exists_graft_ge_gain [Nonempty A] [Nonempty B]
    (W : BridgeWeights A B) {d : A ⊕ B → A ⊕ B → ℝ} (hd : IsTreeMetric d) :
    ∃ a : A, ∃ b : B, score W d + crossMaximum W - crossScore W d ≤
      score W (graftDist d a b) := by
  exact AnomalyScore.exists_graft_ge_gain W hd

theorem optimizer_contains_bridge [Nonempty A] [Nonempty B]
    (W : BridgeWeights A B) (hW : CrossDominant W)
    {d : A ⊕ B → A ⊕ B → ℝ} (hd : IsTreeMetric d)
    (hmax : ∀ e : A ⊕ B → A ⊕ B → ℝ, IsTreeMetric e → score W e ≤ score W d) :
    DisplaysBridge d := by
  exact AnomalyScore.optimizer_contains_bridge W hW hd hmax

theorem approximate_optimizer_deficit [Nonempty A] [Nonempty B]
    (W : BridgeWeights A B) {d : A ⊕ B → A ⊕ B → ℝ} (hd : IsTreeMetric d)
    (empirical : (A ⊕ B → A ⊕ B → ℝ) → ℝ) (E η : ℝ)
    (herr : ∀ e : A ⊕ B → A ⊕ B → ℝ, IsTreeMetric e →
      |empirical e - score W e| ≤ E)
    (hfit : ∀ e : A ⊕ B → A ⊕ B → ℝ, IsTreeMetric e →
      empirical e ≤ empirical d + η) :
    crossMaximum W - crossScore W d ≤ 2 * E + η := by
  exact AnomalyScore.approximate_optimizer_deficit W hd empirical E η herr hfit

theorem centered_square_lipschitz {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    |centeredSquare p - centeredSquare q| ≤ 12 * |p - q| := by
  exact AnomalyScore.centered_square_lipschitz hp0 hp1 hq0 hq1

theorem unbiased_integer_identity {m k : ℝ} (hm : 1 < m) :
    unbiasedCountScore m k = 3 * integerCountScore m k / (m * (m - 1)) + 1 := by
  exact AnomalyScore.unbiased_integer_identity hm

theorem unbiased_plugin_difference {m k : ℝ} (hm : 1 < m) :
    unbiasedCountScore m k - centeredSquare (k / m) =
      -9 * (k / m) * (1 - k / m) / (m - 1) := by
  exact AnomalyScore.unbiased_plugin_difference hm

theorem ordered_pair_count_identity (m k : ℝ) :
    4 * k * (k - 1) - 4 * k * (m - k) + (m - k) * (m - k - 1) =
      9 * k * (k - 1) - 6 * k * (m - 1) + m * (m - 1) := by
  exact AnomalyScore.ordered_pair_count_identity m k

theorem independent_pair_kernel (p : ℝ) :
    4 * p ^ 2 - 4 * p * (1 - p) + (1 - p) ^ 2 = centeredSquare p := by
  exact AnomalyScore.independent_pair_kernel p

end AnomalyScoreChallenge
