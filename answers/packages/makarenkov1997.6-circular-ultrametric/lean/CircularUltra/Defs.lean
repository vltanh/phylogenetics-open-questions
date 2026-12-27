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
