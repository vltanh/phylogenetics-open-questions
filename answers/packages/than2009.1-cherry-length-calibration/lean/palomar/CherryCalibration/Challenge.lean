import Mathlib

/-!
Concrete first-event laws for two protected lineages.  `m` is the total number
of outsider lineages, including populations not yet joined to the focal pair.
`k` is the number currently sharing its population.  Success is a focal-pair
merger before either focal lineage merges with an outsider.
-/
namespace CherryCalibration

noncomputable def rootChance (m : ℕ) : ℝ := 2 / (3 * ((m : ℝ) + 1))
noncomputable def mergerRate (k : ℕ) : ℝ := (k : ℝ) * ((k : ℝ) - 1) / 2
noncomputable def eventRate (k : ℕ) : ℝ := 1 + 2 * (k : ℝ) + mergerRate k
noncomputable def rootProcess : ℕ → ℝ
  | 0 => 0
  | 1 => 1 / 3
  | m + 2 => (1 + mergerRate (m + 2) * rootProcess (m + 1)) / eventRate (m + 2)
noncomputable def waitWeight (k : ℕ) (a b : ℝ) : ℝ := 1 - a * eventRate k - b
noncomputable def stepValue (k : ℕ) (a b pMerge pWait : ℝ) : ℝ :=
  a + (a * mergerRate k + b) * pMerge + waitWeight k a b * pWait

/-- Finite first-event continuations.  The failure branch has value zero and
is therefore absent from `stepValue`.  `a` is the integrated focal pair rate;
`b` is the total probability of outsider mergers in other populations. -/
inductive Continuation : ℕ → ℝ → Prop
  | root (m : ℕ) (hm : 1 ≤ m) : Continuation m (rootProcess m)
  | outside {m : ℕ} {p : ℝ} (hm : 1 ≤ m) (h : Continuation m p) :
      Continuation (m + 1) p
  | step {m k : ℕ} {a b pMerge pWait : ℝ}
      (hm : 2 ≤ m) (hk : 1 ≤ k) (hkm : k ≤ m)
      (ha : 0 ≤ a) (hb : 0 ≤ b) (hw : 0 ≤ waitWeight k a b)
      (hMerge : Continuation (m - 1) pMerge)
      (hWait : Continuation m pWait) :
      Continuation m (stepValue k a b pMerge pWait)
  | mix {m : ℕ} {p q z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1)
      (hp : Continuation m p) (hq : Continuation m q) :
      Continuation m ((1 - z) * p + z * q)

noncomputable def maxFailure (m : ℕ) : ℝ := 1 - rootChance m
def scoreMean (x p : ℝ) : ℝ := x * (1 - p)
noncomputable def staggeredChance (m : ℕ) (z : ℝ) : ℝ :=
  (1 - z) / 3 + z * rootChance m
noncomputable def balancedMean (x y : ℝ) : ℝ := x * (2 / 3 + y / 9)
noncomputable def balancedClade (x y : ℝ) : ℝ :=
  1 - x + x * ((1 - y) / 3 + 2 * y / 9)

/-- Probability of a particular ordered binary score string, for independent loci. -/
def scoreString : ℝ → List Bool → ℝ
  | _, [] => 1
  | mu, b :: bs => (if b then mu else 1 - mu) * scoreString mu bs

end CherryCalibration

namespace CherryCalibrationChallenge
open CherryCalibration

theorem rootProcess_eq (m : ℕ) (hm : 1 ≤ m) : rootProcess m = rootChance m := by
  sorry

theorem root_recurrence (m : ℕ) (hm : 2 ≤ m) :
    eventRate m * rootChance m = 1 + mergerRate m * rootChance (m - 1) := by
  sorry

theorem potential_identity (m k : ℝ) (hm : m ≠ 0) (hm1 : m + 1 ≠ 0) :
    1 + (k * (k - 1) / 2) * (2 / (3 * m) - 2 / (3 * (m + 1)))
      - (1 + 2 * k) * (2 / (3 * (m + 1))) =
    (m - k) * (3 * m - k + 1) / (3 * m * (m + 1)) := by
  sorry

theorem potential_nonnegative (m k : ℝ) (hm : 0 < m) (hk : 1 ≤ k) (hkm : k ≤ m) :
    0 ≤ 1 + (k * (k - 1) / 2) * (2 / (3 * m) - 2 / (3 * (m + 1)))
      - (1 + 2 * k) * (2 / (3 * (m + 1))) := by
  sorry

theorem one_step_lower {m k : ℕ} {a b pMerge pWait : ℝ}
    (hm : 2 ≤ m) (hk : 1 ≤ k) (hkm : k ≤ m)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hw : 0 ≤ waitWeight k a b)
    (hMerge : rootChance (m - 1) ≤ pMerge) (hWait : rootChance m ≤ pWait) :
    rootChance m ≤ stepValue k a b pMerge pWait := by
  sorry

theorem one_step_upper {k : ℕ} {a b pMerge pWait : ℝ}
    (hk : 1 ≤ k) (ha : 0 ≤ a) (hb : 0 ≤ b) (hw : 0 ≤ waitWeight k a b)
    (hMerge : pMerge ≤ 1 / 3) (hWait : pWait ≤ 1 / 3) :
    stepValue k a b pMerge pWait ≤ 1 / 3 := by
  sorry

theorem continuation_bounds {m : ℕ} {p : ℝ} (h : Continuation m p) :
    rootChance m ≤ p ∧ p ≤ 1 / 3 := by
  sorry

theorem continuation_range (m : ℕ) (hm : 1 ≤ m) (p : ℝ) :
    Continuation m p ↔ rootChance m ≤ p ∧ p ≤ 1 / 3 := by
  sorry

theorem score_bounds {m : ℕ} {x p : ℝ} (h : Continuation m p) (hx : 0 ≤ x) :
    (2 / 3) * x ≤ scoreMean x p ∧ scoreMean x p ≤ maxFailure m * x := by
  sorry

theorem survival_interval (m : ℕ) (hm : 1 ≤ m) (mu x : ℝ) (hx : 0 < x) :
    (∃ p : ℝ, Continuation m p ∧ mu = scoreMean x p) ↔
      mu / maxFailure m ≤ x ∧ x ≤ 3 * mu / 2 := by
  sorry

theorem log_length_interval {m : ℕ} {p t mu : ℝ}
    (h : Continuation m p) (ht : 0 ≤ t) (hmu : mu = scoreMean (Real.exp (-t)) p) :
    max 0 (Real.log (2 / 3) - Real.log mu) ≤ t ∧
      t ≤ Real.log (maxFailure m) - Real.log mu := by
  sorry

theorem width_factor (m : ℕ) :
    maxFailure m * (3 / 2) = (3 * (m : ℝ) + 1) / (2 * ((m : ℝ) + 1)) ∧
      maxFailure m * (3 / 2) < 3 / 2 := by
  sorry

theorem log_width (m : ℕ) (hm : 1 ≤ m) :
    Real.log (maxFailure m) - Real.log (2 / 3) =
      Real.log (maxFailure m * (3 / 2)) := by
  sorry

theorem staggered_bounds (m : ℕ) (hm : 1 ≤ m) (z : ℝ) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    Continuation m (staggeredChance m z) := by
  sorry

theorem staggered_mean (m : ℕ) (x z : ℝ) :
    scoreMean x (staggeredChance m z) =
      x * (2 / 3 + z * (maxFailure m - 2 / 3)) := by
  sorry

theorem staggered_attains (m : ℕ) (hm : 1 ≤ m) (p : ℝ)
    (hl : rootChance m ≤ p) (hu : p ≤ 1 / 3) :
    ∃ z : ℝ, 0 ≤ z ∧ z ≤ 1 ∧ p = staggeredChance m z := by
  sorry

theorem staggered_exp_parameters (z : ℝ) (hz0 : 0 < z) (hz1 : z ≤ 1) :
    0 ≤ -Real.log z / 3 ∧ Real.exp (-3 * (-Real.log z / 3)) = z := by
  sorry

theorem confidence_transfer {m : ℕ} {x p mu lo hi : ℝ}
    (hm : 1 ≤ m) (hp : Continuation m p) (hx : 0 < x)
    (hmu : mu = scoreMean x p) (hlo : lo ≤ mu) (hhi : mu ≤ hi) :
    lo / maxFailure m ≤ x ∧ x ≤ 3 * hi / 2 := by
  sorry

theorem balanced_relation (x y : ℝ) : 1 - balancedClade x y = balancedMean x y := by
  sorry

theorem collision_parameters :
    balancedMean (3 / 4) (1 / 2) = 13 / 24 ∧
    balancedMean (13 / 18) (3 / 4) = 13 / 24 ∧
    (0 : ℝ) < 3 / 4 ∧ (3 / 4 : ℝ) < 1 ∧
    (0 : ℝ) < 13 / 18 ∧ (13 / 18 : ℝ) < 1 ∧
    (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧
    (0 : ℝ) < 3 / 4 ∧ (3 / 4 : ℝ) < 1 ∧
    (3 / 4 : ℝ) ≠ 13 / 18 := by
  sorry

theorem collision_all_samples (bs : List Bool) :
    scoreString (balancedMean (3 / 4) (1 / 2)) bs =
      scoreString (balancedMean (13 / 18) (3 / 4)) bs := by
  sorry

end CherryCalibrationChallenge
