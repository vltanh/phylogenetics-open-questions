import CherryCalibration.Main

namespace CherryCalibrationChallenge
open CherryCalibration

theorem rootProcess_eq (m : ℕ) (hm : 1 ≤ m) : rootProcess m = rootChance m := by
  exact CherryCalibration.rootProcess_eq m hm

theorem root_recurrence (m : ℕ) (hm : 2 ≤ m) :
    eventRate m * rootChance m = 1 + mergerRate m * rootChance (m - 1) := by
  exact CherryCalibration.root_recurrence m hm

theorem potential_identity (m k : ℝ) (hm : m ≠ 0) (hm1 : m + 1 ≠ 0) :
    1 + (k * (k - 1) / 2) * (2 / (3 * m) - 2 / (3 * (m + 1)))
      - (1 + 2 * k) * (2 / (3 * (m + 1))) =
    (m - k) * (3 * m - k + 1) / (3 * m * (m + 1)) := by
  exact CherryCalibration.potential_identity m k hm hm1

theorem potential_nonnegative (m k : ℝ) (hm : 0 < m) (hk : 1 ≤ k) (hkm : k ≤ m) :
    0 ≤ 1 + (k * (k - 1) / 2) * (2 / (3 * m) - 2 / (3 * (m + 1)))
      - (1 + 2 * k) * (2 / (3 * (m + 1))) := by
  exact CherryCalibration.potential_nonnegative m k hm hk hkm

theorem one_step_lower {m k : ℕ} {a b pMerge pWait : ℝ}
    (hm : 2 ≤ m) (hk : 1 ≤ k) (hkm : k ≤ m)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hw : 0 ≤ waitWeight k a b)
    (hMerge : rootChance (m - 1) ≤ pMerge) (hWait : rootChance m ≤ pWait) :
    rootChance m ≤ stepValue k a b pMerge pWait := by
  exact CherryCalibration.one_step_lower hm hk hkm ha hb hw hMerge hWait

theorem one_step_upper {k : ℕ} {a b pMerge pWait : ℝ}
    (hk : 1 ≤ k) (ha : 0 ≤ a) (hb : 0 ≤ b) (hw : 0 ≤ waitWeight k a b)
    (hMerge : pMerge ≤ 1 / 3) (hWait : pWait ≤ 1 / 3) :
    stepValue k a b pMerge pWait ≤ 1 / 3 := by
  exact CherryCalibration.one_step_upper hk ha hb hw hMerge hWait

theorem continuation_bounds {m : ℕ} {p : ℝ} (h : Continuation m p) :
    rootChance m ≤ p ∧ p ≤ 1 / 3 := by
  exact CherryCalibration.continuation_bounds h

theorem continuation_range (m : ℕ) (hm : 1 ≤ m) (p : ℝ) :
    Continuation m p ↔ rootChance m ≤ p ∧ p ≤ 1 / 3 := by
  exact CherryCalibration.continuation_range m hm p

theorem score_bounds {m : ℕ} {x p : ℝ} (h : Continuation m p) (hx : 0 ≤ x) :
    (2 / 3) * x ≤ scoreMean x p ∧ scoreMean x p ≤ maxFailure m * x := by
  exact CherryCalibration.score_bounds h hx

theorem survival_interval (m : ℕ) (hm : 1 ≤ m) (mu x : ℝ) (hx : 0 < x) :
    (∃ p : ℝ, Continuation m p ∧ mu = scoreMean x p) ↔
      mu / maxFailure m ≤ x ∧ x ≤ 3 * mu / 2 := by
  exact CherryCalibration.survival_interval m hm mu x hx

theorem log_length_interval {m : ℕ} {p t mu : ℝ}
    (h : Continuation m p) (ht : 0 ≤ t) (hmu : mu = scoreMean (Real.exp (-t)) p) :
    max 0 (Real.log (2 / 3) - Real.log mu) ≤ t ∧
      t ≤ Real.log (maxFailure m) - Real.log mu := by
  exact CherryCalibration.log_length_interval h ht hmu

theorem width_factor (m : ℕ) :
    maxFailure m * (3 / 2) = (3 * (m : ℝ) + 1) / (2 * ((m : ℝ) + 1)) ∧
      maxFailure m * (3 / 2) < 3 / 2 := by
  exact CherryCalibration.width_factor m

theorem log_width (m : ℕ) (hm : 1 ≤ m) :
    Real.log (maxFailure m) - Real.log (2 / 3) =
      Real.log (maxFailure m * (3 / 2)) := by
  exact CherryCalibration.log_width m hm

theorem staggered_bounds (m : ℕ) (hm : 1 ≤ m) (z : ℝ) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    Continuation m (staggeredChance m z) := by
  exact CherryCalibration.staggered_bounds m hm z hz0 hz1

theorem staggered_mean (m : ℕ) (x z : ℝ) :
    scoreMean x (staggeredChance m z) =
      x * (2 / 3 + z * (maxFailure m - 2 / 3)) := by
  exact CherryCalibration.staggered_mean m x z

theorem staggered_attains (m : ℕ) (hm : 1 ≤ m) (p : ℝ)
    (hl : rootChance m ≤ p) (hu : p ≤ 1 / 3) :
    ∃ z : ℝ, 0 ≤ z ∧ z ≤ 1 ∧ p = staggeredChance m z := by
  exact CherryCalibration.staggered_attains m hm p hl hu

theorem staggered_exp_parameters (z : ℝ) (hz0 : 0 < z) (hz1 : z ≤ 1) :
    0 ≤ -Real.log z / 3 ∧ Real.exp (-3 * (-Real.log z / 3)) = z := by
  exact CherryCalibration.staggered_exp_parameters z hz0 hz1

theorem confidence_transfer {m : ℕ} {x p mu lo hi : ℝ}
    (hm : 1 ≤ m) (hp : Continuation m p) (hx : 0 < x)
    (hmu : mu = scoreMean x p) (hlo : lo ≤ mu) (hhi : mu ≤ hi) :
    lo / maxFailure m ≤ x ∧ x ≤ 3 * hi / 2 := by
  exact CherryCalibration.confidence_transfer hm hp hx hmu hlo hhi

theorem balanced_relation (x y : ℝ) : 1 - balancedClade x y = balancedMean x y := by
  exact CherryCalibration.balanced_relation x y

theorem collision_parameters :
    balancedMean (3 / 4) (1 / 2) = 13 / 24 ∧
    balancedMean (13 / 18) (3 / 4) = 13 / 24 ∧
    (0 : ℝ) < 3 / 4 ∧ (3 / 4 : ℝ) < 1 ∧
    (0 : ℝ) < 13 / 18 ∧ (13 / 18 : ℝ) < 1 ∧
    (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧
    (0 : ℝ) < 3 / 4 ∧ (3 / 4 : ℝ) < 1 ∧
    (3 / 4 : ℝ) ≠ 13 / 18 := by
  exact CherryCalibration.collision_parameters

theorem collision_all_samples (bs : List Bool) :
    scoreString (balancedMean (3 / 4) (1 / 2)) bs =
      scoreString (balancedMean (13 / 18) (3 / 4)) bs := by
  exact CherryCalibration.collision_all_samples bs

end CherryCalibrationChallenge
