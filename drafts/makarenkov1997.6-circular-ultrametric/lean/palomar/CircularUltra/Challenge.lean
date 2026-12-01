module
public import Mathlib.Tactic
@[expose] public noncomputable section
-- BEGIN SHARED DEFINITIONS
namespace CircularUltra

/-- Each row is an ordered pair's nonempty interval of gaps. -/
structure System (R G : Type*) where
  incidence : R → G → Prop
  data : R → ℝ
  cap : G → ℝ
  minor : R → ℝ
  cap_le : ∀ r g, incidence r g → cap g ≤ data r
  cap_attained : ∀ g, ∃ r, incidence r g ∧ data r = cap g
  le_minor : ∀ r g, incidence r g → cap g ≤ minor r
  minor_attained : ∀ r, ∃ g, incidence r g ∧ cap g = minor r

/-- A gap vector meets both sides of each interval constraint for radius e. -/
def Fits {R G : Type*} (S : System R G) (e : ℝ) (w : G → ℝ) : Prop :=
  (∀ r g, S.incidence r g → w g ≤ S.data r + e) ∧
  ∀ r, ∃ g, S.incidence r g ∧ S.data r - e ≤ w g

end CircularUltra
-- END SHARED DEFINITIONS

namespace CircularUltraChallenge
open CircularUltra

/-- Theorem 1. -/
theorem below_data {R G : Type*} (S : System R G) (r : R) :
    S.minor r ≤ S.data r := by
  sorry

/-- Theorem 1. -/
theorem upper_cap {R G : Type*} (S : System R G) (w : G → ℝ) (e : ℝ) :
    (∀ r g, S.incidence r g → w g ≤ S.data r + e) ↔ ∀ g, w g ≤ S.cap g + e := by
  sorry

/-- Theorem 1. -/
theorem feasible_radius {R G : Type*} (S : System R G) (e : ℝ) :
    (∃ w, Fits S e w) ↔ ∀ r, S.data r - S.minor r ≤ 2*e := by
  sorry

/-- Theorem 1. -/
theorem optimal_radius {R G : Type*} (S : System R G) (d : ℝ) (a : R)
    (bound : ∀ r, S.data r-S.minor r ≤ d) (hit : S.data a-S.minor a=d) :
    (∃ w, Fits S (d/2) w) ∧ ∀ e, (∃ w, Fits S e w) → d/2 ≤ e := by
  sorry

/-- Theorem 2. -/
theorem circle_choice {I : Type*} (radius : I → ℝ) (winner : I)
    (best : ∀ i, radius winner ≤ radius i) (e : ℝ) :
    (∃ i, radius i ≤ e) ↔ radius winner ≤ e := by
  sorry

/-- Theorem 3. -/
theorem rectangle_split (inner cross : ℝ) (h : ℝ) :
    max inner cross - h = max (inner-h) (cross-h) := by
  sorry

end CircularUltraChallenge
