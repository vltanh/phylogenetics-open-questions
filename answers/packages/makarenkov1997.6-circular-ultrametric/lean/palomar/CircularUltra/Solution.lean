module
public import CircularUltra.Results
public section
namespace CircularUltraChallenge
open CircularUltra

/-- Theorem 1. -/
theorem below_data {R G : Type*} (S : System R G) (r : R) :
    S.minor r ≤ S.data r := by
  exact CircularUltra.below_data S r

/-- Theorem 1. -/
theorem upper_cap {R G : Type*} (S : System R G) (w : G → ℝ) (e : ℝ) :
    (∀ r g, S.incidence r g → w g ≤ S.data r + e) ↔ ∀ g, w g ≤ S.cap g + e := by
  exact CircularUltra.upper_cap S w e

/-- Theorem 1. -/
theorem feasible_radius {R G : Type*} (S : System R G) (e : ℝ) :
    (∃ w, Fits S e w) ↔ ∀ r, S.data r - S.minor r ≤ 2*e := by
  exact CircularUltra.feasible_radius S e

/-- Theorem 1. -/
theorem optimal_radius {R G : Type*} (S : System R G) (d : ℝ) (a : R)
    (bound : ∀ r, S.data r-S.minor r ≤ d) (hit : S.data a-S.minor a=d) :
    (∃ w, Fits S (d/2) w) ∧ ∀ e, (∃ w, Fits S e w) → d/2 ≤ e := by
  exact CircularUltra.optimal_radius S d a bound hit

/-- Theorem 2. -/
theorem circle_choice {I : Type*} (radius : I → ℝ) (winner : I)
    (best : ∀ i, radius winner ≤ radius i) (e : ℝ) :
    (∃ i, radius i ≤ e) ↔ radius winner ≤ e := by
  exact CircularUltra.circle_choice radius winner best e

/-- Theorem 3. -/
theorem rectangle_split (inner cross : ℝ) (h : ℝ) :
    max inner cross - h = max (inner-h) (cross-h) := by
  exact CircularUltra.rectangle_split inner cross h

end CircularUltraChallenge
