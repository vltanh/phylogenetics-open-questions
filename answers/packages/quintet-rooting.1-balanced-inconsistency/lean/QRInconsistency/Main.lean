import QRInconsistency.Profiles
import QRInconsistency.FiniteExperiment

namespace QRInconsistency

open scoped BigOperators Topology

theorem profileGap_pos (x y z : ℝ)
    (hx : 0 < x ∧ x < 1) (hy : 0 < y ∧ y < 1) (hz : 0 < z ∧ z < 1) :
    0 < profileGap x y z := by
  have h := positive_profile x y z hx hy hz
  unfold profileGap
  exact lt_min (sub_pos.mpr h.2.2.2.2.1)
    (lt_min (sub_pos.mpr h.2.2.2.2.2)
      (lt_min (sub_pos.mpr h.2.2.1)
        (lt_min (sub_pos.mpr h.2.2.2.1) (sub_pos.mpr h.2.1))))

set_option maxHeartbeats 1600000 in
theorem law_level_gap (x y z : ℝ)
    (hx : 0 < x ∧ x < 1) (hy : 0 < y ∧ y < 1) (hz : 0 < z ∧ z < 1) :
    LevelGap (balancedLaw x y z) (profileGap x y z) := by
  have hp := positive_profile x y z hx hy hz
  have h1 : profileGap x y z ≤ massLeading x y z - massSecond x y z :=
    min_le_left _ _
  have h2 : profileGap x y z ≤ massLeading x y z - massSide x y z :=
    le_trans (min_le_right _ _) (min_le_left _ _)
  have h3 : profileGap x y z ≤ massSecond x y z - massMiddle x y z :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have h4 : profileGap x y z ≤ massSide x y z - massMiddle x y z :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (min_le_left _ _)))
  have h5 : profileGap x y z ≤ massMiddle x y z - massRare x y z :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (min_le_right _ _)))
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    norm_num [level, leading, second, side, middle] at hij <;>
    norm_num [balancedLaw, leading, second, side, middle] <;>
    linarith [hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2]

theorem balanced_middle_mass (x y z : ℝ) :
    MiddleMass (balancedLaw x y z) (massMiddle x y z) := by
  norm_num [MiddleMass, balancedLaw, leading, second, side, middle]

theorem balanced_failure_bound (x y z weight : ℝ)
    (hx : 0 < x ∧ x < 1) (hy : 0 < y ∧ y < 1) (hz : 0 < z ∧ z < 1)
    (hw : 1 ≤ weight) (n : ℕ) :
    massMiddle x y z / 3 - 4 / (((n + 1 : ℕ) : ℝ) * profileGap x y z ^ 2) ≤
      probability (balancedLaw x y z) (n + 1)
        (fun w => StrictWrong weight (empirical (n + 1) w)) := by
  apply finite_qr_error_lower (balancedLaw x y z)
    (fun i => (law_positive x y z hx hy hz i).le)
    (law_normalizes x y z) (balanced_middle_mass x y z)
    (middle_lt_third x y z hx hy hz).le (profileGap_pos x y z hx hy hz)
    (law_level_gap x y z hx hy hz) n
  intro f hf hc
  exact full_weighted_wrong f weight hf hw hc

theorem balanced_positive_error (x y z weight : ℝ)
    (hx : 0 < x ∧ x < 1) (hy : 0 < y ∧ y < 1) (hz : 0 < z ∧ z < 1)
    (hw : 1 ≤ weight) (n : ℕ)
    (hn : 24 ≤ (((n + 1 : ℕ) : ℝ) * profileGap x y z ^ 2) * massMiddle x y z) :
    massMiddle x y z / 6 ≤ probability (balancedLaw x y z) (n + 1)
      (fun w => StrictWrong weight (empirical (n + 1) w)) := by
  have hp := positive_profile x y z hx hy hz
  apply explicit_positive_error (balancedLaw x y z)
    (fun i => (law_positive x y z hx hy hz i).le)
    (law_normalizes x y z) (balanced_middle_mass x y z)
    (lt_trans hp.1 hp.2.1) (middle_lt_third x y z hx hy hz).le
    (profileGap_pos x y z hx hy hz) (law_level_gap x y z hx hy hz) n hn
  intro f hf hc
  exact full_weighted_wrong f weight hf hw hc

theorem balanced_eventual_error (x y z weight : ℝ)
    (hx : 0 < x ∧ x < 1) (hy : 0 < y ∧ y < 1) (hz : 0 < z ∧ z < 1)
    (hw : 1 ≤ weight) :
    0 < massMiddle x y z / 6 ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      massMiddle x y z / 6 ≤ probability (balancedLaw x y z) (n + 1)
        (fun w => StrictWrong weight (empirical (n + 1) w)) := by
  have hp := positive_profile x y z hx hy hz
  have hq : 0 < massMiddle x y z := lt_trans hp.1 hp.2.1
  have hg := profileGap_pos x y z hx hy hz
  have hd : 0 < profileGap x y z ^ 2 * massMiddle x y z := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (24 / (profileGap x y z ^ 2 * massMiddle x y z))
  refine ⟨by positivity, N, ?_⟩
  intro n hn
  apply balanced_positive_error x y z weight hx hy hz hw n
  have hNr : (N : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.le_trans hn (Nat.le_succ n))
  have hbound := (div_lt_iff₀ hd).mp hN
  have hmul := mul_le_mul_of_nonneg_right hNr hd.le
  nlinarith

theorem balanced_not_tendsto_zero (x y z weight : ℝ)
    (hx : 0 < x ∧ x < 1) (hy : 0 < y ∧ y < 1) (hz : 0 < z ∧ z < 1)
    (hw : 1 ≤ weight) :
    ¬Filter.Tendsto (fun n : ℕ => probability (balancedLaw x y z) (n + 1)
      (fun w => StrictWrong weight (empirical (n + 1) w))) Filter.atTop (nhds 0) := by
  intro ht
  obtain ⟨he, N, hN⟩ := balanced_eventual_error x y z weight hx hy hz hw
  have hsmall : ∀ᶠ n : ℕ in Filter.atTop,
      probability (balancedLaw x y z) (n + 1)
        (fun w => StrictWrong weight (empirical (n + 1) w)) < massMiddle x y z / 6 :=
    (tendsto_order.1 ht).2 _ he
  have hlarge : ∀ᶠ n : ℕ in Filter.atTop,
      massMiddle x y z / 6 ≤ probability (balancedLaw x y z) (n + 1)
        (fun w => StrictWrong weight (empirical (n + 1) w)) :=
    Filter.eventually_atTop.2 ⟨N, hN⟩
  obtain ⟨n, hbad⟩ := (hsmall.and hlarge).exists
  exact (not_lt_of_ge hbad.2) hbad.1

theorem strict_witness_excludes_minimizer {ι : Type*} (score : ι → ℝ)
    (truth witness chosen : ι) (hw : score witness < score truth)
    (hm : ∀ i, score chosen ≤ score i) : chosen ≠ truth := by
  intro heq
  subst chosen
  exact (not_lt_of_ge (hm witness)) hw

end QRInconsistency
