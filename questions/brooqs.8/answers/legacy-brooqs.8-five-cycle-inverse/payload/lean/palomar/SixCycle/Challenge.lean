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

namespace SixCycleChallenge
open SixCycle

theorem half_u_identity (m p q r : ℝ) :
    (halfU m p q r + 3*halfT m p q r)*q*(1-r) =
      4*halfT m p q r*(2*q+3) := by
  sorry

theorem half_w_identity (m p q r : ℝ) :
    (halfW m p q r + 3*halfT m p q r)*q*(1-p) =
      4*halfT m p q r*(2*q+3) := by
  sorry

theorem half_mass_identity (m p q r : ℝ) :
    16*halfT m p q r*m*(2*q+3)^2 =
      3*(halfU m p q r+3*halfT m p q r)*
        (halfW m p q r+3*halfT m p q r)*q := by
  sorry

theorem half_r_change (m p q r mm pp qq rr : ℝ)
    (ha : HalfValid m p q r) (hb : HalfValid mm pp qq rr)
    (hu : halfU m p q r = halfU mm pp qq rr)
    (ht : halfT m p q r = halfT mm pp qq rr) :
    qq*(2*q+3)*(rr-r) = 3*(1-r)*(qq-q) := by
  sorry

theorem half_p_change (m p q r mm pp qq rr : ℝ)
    (ha : HalfValid m p q r) (hb : HalfValid mm pp qq rr)
    (hw : halfW m p q r = halfW mm pp qq rr)
    (ht : halfT m p q r = halfT mm pp qq rr) :
    qq*(2*q+3)*(pp-p) = 3*(1-p)*(qq-q) := by
  sorry

theorem half_m_change (m p q r mm pp qq rr : ℝ)
    (hu : halfU m p q r = halfU mm pp qq rr)
    (hw : halfW m p q r = halfW mm pp qq rr)
    (ht : halfT m p q r = halfT mm pp qq rr) :
    16*halfT m p q r*(mm-m)*(2*q+3)^2*(2*qq+3)^2 =
      3*(halfU m p q r+3*halfT m p q r)*
        (halfW m p q r+3*halfT m p q r)*
        (qq-q)*(9-4*q*qq) := by
  sorry

theorem half_strict_order (m p q r mm pp qq rr : ℝ)
    (ha : HalfValid m p q r) (hb : HalfValid mm pp qq rr)
    (hu : halfU m p q r = halfU mm pp qq rr)
    (hw : halfW m p q r = halfW mm pp qq rr)
    (ht : halfT m p q r = halfT mm pp qq rr)
    (hq : q < qq) : p < pp ∧ r < rr ∧ m < mm := by
  sorry

theorem half_same_middle (m p q r mm pp qq rr : ℝ)
    (ha : HalfValid m p q r) (hb : HalfValid mm pp qq rr)
    (hu : halfU m p q r = halfU mm pp qq rr)
    (hw : halfW m p q r = halfW mm pp qq rr)
    (ht : halfT m p q r = halfT mm pp qq rr)
    (hq : q = qq) : m = mm ∧ p = pp ∧ r = rr := by
  sorry

theorem six_positive (g x1 x2 x3 x4 : ℝ) (h : GoodSix g x1 x2 x3 x4) :
    0 < obsA g x1 x2 x3 x4 ∧ 0 < obsC g x1 x2 x3 x4 ∧
    0 < obsG g x1 x2 x3 x4 ∧ 0 < obsD g x1 x2 x3 x4 ∧
    0 < obsJ g x1 x2 x3 x4 ∧ 0 < obsI g x1 x2 x3 x4 := by
  sorry

theorem six_injective (g x1 x2 x3 x4 g' y1 y2 y3 y4 : ℝ)
    (ha : GoodSix g x1 x2 x3 x4) (hb : GoodSix g' y1 y2 y3 y4)
    (hA : obsA g x1 x2 x3 x4 = obsA g' y1 y2 y3 y4)
    (hC : obsC g x1 x2 x3 x4 = obsC g' y1 y2 y3 y4)
    (hG : obsG g x1 x2 x3 x4 = obsG g' y1 y2 y3 y4)
    (hD : obsD g x1 x2 x3 x4 = obsD g' y1 y2 y3 y4)
    (hJ : obsJ g x1 x2 x3 x4 = obsJ g' y1 y2 y3 y4)
    (hI : obsI g x1 x2 x3 x4 = obsI g' y1 y2 y3 y4) :
    g=g' ∧ x1=y1 ∧ x2=y2 ∧ x3=y3 ∧ x4=y4 := by
  sorry

theorem center_polynomial (u v : ℝ) (hu : 0 < u) (hu1 : u < 1)
    (hv : 0 < v) (hv1 : v < 1) :
    poly (centerR u v) (centerS u v) (u*v) = 0 := by
  sorry

theorem six_middle_quadratic (g x1 x2 x3 x4 : ℝ) (h : GoodSix g x1 x2 x3 x4) :
    poly (obsJ g x1 x2 x3 x4 / obsD g x1 x2 x3 x4)
      (obsC g x1 x2 x3 x4 / obsG g x1 x2 x3 x4)
      (x2*x3) = 0 := by
  sorry

theorem flip_involution (u : ℝ) (hu : 0 < u) (hu1 : u < 1) : flip (flip u) = u := by
  sorry

theorem other_middle_root (u v : ℝ) (hu : 0 < u) (hu1 : u < 1)
    (hv : 0 < v) (hv1 : v < 1) :
    poly (centerR u v) (centerS u v) (flip u * flip v) = 0 := by
  sorry

end SixCycleChallenge
