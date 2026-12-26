import Mathlib

noncomputable section

namespace CherryTVChallenge

open scoped BigOperators

abbrev Mass := ℕ → ℝ

def point (j : ℕ) : Mass := fun k => if k = j then 1 else 0

def shift (p : Mass) : Mass
  | 0 => 0
  | k + 1 => p k

def birth (n d : ℝ) (p : Mass) : Mass :=
  fun k => (n - 2 * ((k : ℝ) + 1)) / d * p k

def stay (n d : ℝ) (p : Mass) : Mass :=
  fun k => (1 - (n - 2 * ((k : ℝ) + 1)) / d) * p k

def advance (n d : ℝ) (p : Mass) : Mass :=
  fun k => stay n d p k + shift (birth n d p) k

def mass (N : ℕ) (p : Mass) : ℝ := ∑ k ∈ Finset.range (N + 1), p k

def mean (N : ℕ) (p : Mass) : ℝ :=
  ∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 1) * p k

def tv (N : ℕ) (p q : Mass) : ℝ :=
  (∑ k ∈ Finset.range (N + 1), |p k - q k|) / 2

def Supported (n : ℕ) (p : Mass) : Prop :=
  ∀ k, n < 2 * (k + 1) → p k = 0

def IsLaw (n : ℕ) (p : Mass) : Prop :=
  (∀ k, 0 ≤ p k) ∧ Supported n p ∧ mass n p = 1

def rootY : ℕ → Mass
  | 0 => point 0
  | t + 1 => advance (t + 2) (t + 2) (rootY t)

def unrootY : ℕ → Mass
  | 0 => point 1
  | t + 1 => advance (t + 4) (t + 4) (unrootY t)

def rootP : ℕ → Mass
  | 0 => point 0
  | t + 1 => advance (t + 2) (2 * (t + 2) - 1) (rootP t)

def unrootP : ℕ → Mass
  | 0 => point 1
  | t + 1 => advance (t + 4) (2 * (t + 4) - 3) (unrootP t)

def yBound (t : ℕ) : ℝ := 4 / (((t : ℝ) + 3) * (t + 2))

def pBound (t : ℕ) : ℝ :=
  2 * ((t : ℝ) + 4) * (t + 3) /
    ((2 * t + 3) * (2 * t + 5) * (t + 2))

def yDistance (t : ℕ) : ℝ := tv (t + 4) (rootY (t + 2)) (unrootY t)

def pDistance (t : ℕ) : ℝ := tv (t + 4) (rootP (t + 2)) (unrootP t)

theorem rootY_law (t : ℕ) : IsLaw (t + 2) (rootY t) := by
  sorry

theorem unrootY_law (t : ℕ) : IsLaw (t + 4) (unrootY t) := by
  sorry

theorem rootP_law (t : ℕ) : IsLaw (t + 2) (rootP t) := by
  sorry

theorem unrootP_law (t : ℕ) : IsLaw (t + 4) (unrootP t) := by
  sorry

theorem advance_mean {n : ℕ} {d : ℝ} {p : Mass} (hp : IsLaw n p) :
    mean (n + 1) (advance n d p) = mean n p + ((n : ℝ) - 2 * mean n p) / d := by
  sorry

theorem rootP_mean (t : ℕ) :
    mean (t + 2) (rootP t) =
      ((t : ℝ) + 2) * (t + 1) / (2 * (2 * t + 1)) := by
  sorry

theorem unrootP_mean (t : ℕ) :
    mean (t + 4) (unrootP t) =
      ((t : ℝ) + 4) * (t + 3) / (2 * (2 * t + 3)) := by
  sorry

theorem pda_mean_gap (t : ℕ) :
    mean (t + 4) (unrootP t) - mean (t + 4) (rootP (t + 2)) =
      ((t : ℝ) + 4) * (t + 3) / ((2 * t + 3) * (2 * t + 5)) := by
  sorry

theorem gradient_identity (t k : ℕ) :
    unrootY t k - rootY (t + 2) k =
      yBound t * (shift (rootY t) k - rootY t k) := by
  sorry

theorem exact_distance (t : ℕ) :
    yDistance t = yBound t / 2 *
      ∑ k ∈ Finset.range (t + 5), |shift (rootY t) k - rootY t k| := by
  sorry

theorem yule_upper_bound (t : ℕ) : yDistance t ≤ yBound t := by
  sorry

theorem mean_gap_le_width_tv {n : ℕ} {p q : Mass}
    (hn : 2 ≤ n) (hp : IsLaw n p) (hq : IsLaw n q) :
    mean n q - mean n p ≤ ((n : ℝ) / 2 - 1) * tv n p q := by
  sorry

theorem pda_lower_bound (t : ℕ) : pBound t ≤ pDistance t := by
  sorry

theorem bounds_strictly_separated (t : ℕ) : yBound t < pBound t := by
  sorry

theorem cherry_tv_comparison (t : ℕ) :
    yDistance t ≤ yBound t ∧ yBound t < pBound t ∧ pBound t ≤ pDistance t := by
  sorry

theorem yule_strictly_below_pda (t : ℕ) : yDistance t < pDistance t := by
  sorry

theorem yule_epsilon_bound (t : ℕ) (ε : ℝ) (hε : 0 < ε)
    (ht : 4 / ε < ((t : ℝ) + 3) * (t + 2)) : yDistance t < ε := by
  sorry

theorem yule_distance_tends_to_zero :
    Filter.Tendsto yDistance Filter.atTop (nhds 0) := by
  sorry

end CherryTVChallenge
