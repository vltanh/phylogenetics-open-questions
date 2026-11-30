import Mathlib

-- BEGIN SIX-CYCLE DEFINITIONS
noncomputable section
namespace SixCycle

def HalfValid (m p q r : ℝ) : Prop :=
  0 < m ∧ 0 < p ∧ p < 1 ∧ 0 < q ∧ q < 1 ∧ 0 < r ∧ r < 1

def GoodSix (g x1 x2 x3 x4 : ℝ) : Prop :=
  0 < g ∧ g < 1 ∧ 0 < x1 ∧ x1 < 1 ∧ 0 < x2 ∧ x2 < 1 ∧
  0 < x3 ∧ x3 < 1 ∧ 0 < x4 ∧ x4 < 1

def halfU (m p q r : ℝ) : ℝ :=
  m * (1-p) * (12 + 5*q + 3*q*r) / 3
def halfW (m p q r : ℝ) : ℝ :=
  m * (1-r) * (12 + 5*q + 3*p*q) / 3
def halfT (m p q r : ℝ) : ℝ :=
  m * q * (1-p) * (1-r) / 3

-- The six linear contrasts used by the inverse; other contrasts are positive
-- and tested by the independent exact 15-quartet implementation.
def obsA (g x1 x2 x3 x4 : ℝ) : ℝ := halfU (1-g) x2 x3 x4
def obsC (g x1 x2 x3 x4 : ℝ) : ℝ := halfW (1-g) x2 x3 x4
def obsG (g x1 x2 x3 x4 : ℝ) : ℝ := halfT (1-g) x2 x3 x4
def obsJ (g x1 x2 x3 x4 : ℝ) : ℝ := halfU g x1 x2 x3
def obsI (g x1 x2 x3 x4 : ℝ) : ℝ := halfW g x1 x2 x3
def obsD (g x1 x2 x3 x4 : ℝ) : ℝ := halfT g x1 x2 x3

def poly (R S t : ℝ) : ℝ :=
  (R+3)*(S+3)*t^2 + (12*(R+S+6)-(R-5)*(S-5))*t+144
def centerR (u v : ℝ) : ℝ := (3*u*v+5*u+12)/(u*(1-v))
def centerS (u v : ℝ) : ℝ := (3*u*v+5*v+12)/(v*(1-u))
def flip (u : ℝ) : ℝ := 3*(1-u)/(2*u+3)

end SixCycle
-- END SIX-CYCLE DEFINITIONS
