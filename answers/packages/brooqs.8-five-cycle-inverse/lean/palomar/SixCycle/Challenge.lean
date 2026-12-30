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

/-- A rooted path has one major split and two equal minor splits. -/
def splitProb (t : ℝ) (major : Bool) : ℝ := if major then 1-2*t/3 else t/3

def parentMix (g t u : ℝ) (a b : Bool) : ℝ :=
  g * splitProb t a + (1-g) * splitProb u b

/-- Upper triangle in lexicographic order. The summands use the remaining
pairs in lexicographic order for each fixed pair of labels. -/
def rawSix (g x1 x2 x3 x4 : ℝ) : ℕ → ℕ → ℝ
  | 0, 1 =>
    parentMix g (x1) (x2) true false +
    parentMix g (x1) (x2*x3) true false +
    parentMix g (x1) (x2*x3*x4) true false +
    parentMix g (x1*x2) (x3) true false +
    parentMix g (x1*x2) (x3*x4) true false +
    parentMix g (x1*x2*x3) (x4) true false
  | 0, 2 =>
    parentMix g (x1) (x2) false false +
    parentMix g (x1) (x2*x3) false false +
    parentMix g (x1) (x2*x3*x4) false false +
    parentMix g (x2) (x3) true false +
    parentMix g (x2) (x3*x4) true false +
    parentMix g (x2*x3) (x4) true false
  | 0, 3 =>
    parentMix g (x1) (x2) false true +
    parentMix g (x1*x2) (x3) false false +
    parentMix g (x1*x2) (x3*x4) false false +
    parentMix g (x2) (x3) false false +
    parentMix g (x2) (x3*x4) false false +
    parentMix g (x3) (x4) true false
  | 0, 4 =>
    parentMix g (x1) (x2*x3) false true +
    parentMix g (x1*x2) (x3) false true +
    parentMix g (x1*x2*x3) (x4) false false +
    parentMix g (x2) (x3) false true +
    parentMix g (x2*x3) (x4) false false +
    parentMix g (x3) (x4) false false
  | 0, 5 =>
    parentMix g (x1) (x2*x3*x4) false true +
    parentMix g (x1*x2) (x3*x4) false true +
    parentMix g (x1*x2*x3) (x4) false true +
    parentMix g (x2) (x3*x4) false true +
    parentMix g (x2*x3) (x4) false true +
    parentMix g (x3) (x4) false true
  | 1, 2 =>
    parentMix g (x1) (x2) false true +
    parentMix g (x1) (x2*x3) false true +
    parentMix g (x1) (x2*x3*x4) false true +
    parentMix g (x2) (x2) true true +
    parentMix g (x2) (x2) true true +
    parentMix g (x2*x3) (x2*x3) true true
  | 1, 3 =>
    parentMix g (x1) (x2) false false +
    parentMix g (x1*x2) (x3) false true +
    parentMix g (x1*x2) (x3*x4) false true +
    parentMix g (x2) (x2) false false +
    parentMix g (x2) (x2) false false +
    parentMix g (x3) (x3) true true
  | 1, 4 =>
    parentMix g (x1) (x2*x3) false false +
    parentMix g (x1*x2) (x3) false false +
    parentMix g (x1*x2*x3) (x4) false true +
    parentMix g (x2) (x2) false false +
    parentMix g (x2*x3) (x2*x3) false false +
    parentMix g (x3) (x3) false false
  | 1, 5 =>
    parentMix g (x1) (x2*x3*x4) false false +
    parentMix g (x1*x2) (x3*x4) false false +
    parentMix g (x1*x2*x3) (x4) false false +
    parentMix g (x2) (x2) false false +
    parentMix g (x2*x3) (x2*x3) false false +
    parentMix g (x3) (x3) false false
  | 2, 3 =>
    parentMix g (x1) (x2) true false +
    parentMix g (x2) (x3) false true +
    parentMix g (x2) (x3*x4) false true +
    parentMix g (x2) (x2) false false +
    parentMix g (x2) (x2) false false +
    parentMix g (x3) (x3) true true
  | 2, 4 =>
    parentMix g (x1) (x2*x3) true false +
    parentMix g (x2) (x3) false false +
    parentMix g (x2*x3) (x4) false true +
    parentMix g (x2) (x2) false false +
    parentMix g (x2*x3) (x2*x3) false false +
    parentMix g (x3) (x3) false false
  | 2, 5 =>
    parentMix g (x1) (x2*x3*x4) true false +
    parentMix g (x2) (x3*x4) false false +
    parentMix g (x2*x3) (x4) false false +
    parentMix g (x2) (x2) false false +
    parentMix g (x2*x3) (x2*x3) false false +
    parentMix g (x3) (x3) false false
  | 3, 4 =>
    parentMix g (x1*x2) (x3) true false +
    parentMix g (x2) (x3) true false +
    parentMix g (x3) (x4) false true +
    parentMix g (x2) (x2) true true +
    parentMix g (x3) (x3) false false +
    parentMix g (x3) (x3) false false
  | 3, 5 =>
    parentMix g (x1*x2) (x3*x4) true false +
    parentMix g (x2) (x3*x4) true false +
    parentMix g (x3) (x4) false false +
    parentMix g (x2) (x2) true true +
    parentMix g (x3) (x3) false false +
    parentMix g (x3) (x3) false false
  | 4, 5 =>
    parentMix g (x1*x2*x3) (x4) true false +
    parentMix g (x2*x3) (x4) true false +
    parentMix g (x3) (x4) true false +
    parentMix g (x2*x3) (x2*x3) true true +
    parentMix g (x3) (x3) true true +
    parentMix g (x3) (x3) true true
  | _, _ => 0

def coord (u : ℝ) := u/(2*u+3)
def inner (u v : ℝ) := (1-v)*coord u
def slope (k l : ℝ) := (3-10*k+8*k*l)/(5*(1-2*l))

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

theorem aggregate_A (g x1 x2 x3 x4 : ℝ) :
    rawSix g x1 x2 x3 x4 0 3 + rawSix g x1 x2 x3 x4 1 2 -
      rawSix g x1 x2 x3 x4 0 2 - rawSix g x1 x2 x3 x4 1 3 =
      obsA g x1 x2 x3 x4 := by
  sorry

theorem aggregate_B (g x1 x2 x3 x4 : ℝ) :
    rawSix g x1 x2 x3 x4 0 4 + rawSix g x1 x2 x3 x4 1 3 -
      rawSix g x1 x2 x3 x4 0 3 - rawSix g x1 x2 x3 x4 1 4 =
      4*(1-g)*(1-x3)*(x2+x4+3)/3 := by
  sorry

theorem aggregate_C (g x1 x2 x3 x4 : ℝ) :
    rawSix g x1 x2 x3 x4 0 5 + rawSix g x1 x2 x3 x4 1 4 -
      rawSix g x1 x2 x3 x4 0 4 - rawSix g x1 x2 x3 x4 1 5 =
      obsC g x1 x2 x3 x4 := by
  sorry

theorem aggregate_D (g x1 x2 x3 x4 : ℝ) :
    rawSix g x1 x2 x3 x4 1 4 + rawSix g x1 x2 x3 x4 2 3 -
      rawSix g x1 x2 x3 x4 1 3 - rawSix g x1 x2 x3 x4 2 4 =
      obsD g x1 x2 x3 x4 := by
  sorry

theorem aggregate_E (g x1 x2 x3 x4 : ℝ) :
    rawSix g x1 x2 x3 x4 1 5 + rawSix g x1 x2 x3 x4 2 4 -
      rawSix g x1 x2 x3 x4 1 4 - rawSix g x1 x2 x3 x4 2 5 =
      0 := by
  sorry

theorem aggregate_J (g x1 x2 x3 x4 : ℝ) :
    rawSix g x1 x2 x3 x4 0 1 + rawSix g x1 x2 x3 x4 2 5 -
      rawSix g x1 x2 x3 x4 1 5 - rawSix g x1 x2 x3 x4 0 2 =
      obsJ g x1 x2 x3 x4 := by
  sorry

theorem aggregate_G (g x1 x2 x3 x4 : ℝ) :
    rawSix g x1 x2 x3 x4 2 5 + rawSix g x1 x2 x3 x4 3 4 -
      rawSix g x1 x2 x3 x4 2 4 - rawSix g x1 x2 x3 x4 3 5 =
      obsG g x1 x2 x3 x4 := by
  sorry

theorem aggregate_H (g x1 x2 x3 x4 : ℝ) :
    rawSix g x1 x2 x3 x4 0 2 + rawSix g x1 x2 x3 x4 3 5 -
      rawSix g x1 x2 x3 x4 2 5 - rawSix g x1 x2 x3 x4 0 3 =
      4*g*(1-x2)*(x1+x3+3)/3 := by
  sorry

theorem aggregate_I (g x1 x2 x3 x4 : ℝ) :
    rawSix g x1 x2 x3 x4 0 3 + rawSix g x1 x2 x3 x4 4 5 -
      rawSix g x1 x2 x3 x4 3 5 - rawSix g x1 x2 x3 x4 0 4 =
      obsI g x1 x2 x3 x4 := by
  sorry

theorem mass_chart (m p q r : ℝ) (h : HalfValid m p q r) :
    4*halfT m p q r/(halfW m p q r + 3*halfT m p q r) = inner q p ∧
    4*halfT m p q r/(halfU m p q r + 3*halfT m p q r) = inner q r ∧
    m = halfT m p q r/(inner q p*inner q r) * (coord q*(1-2*coord q)) := by
  sorry

theorem chart_bounds (u v : ℝ) (hu : 0 < u) (hu1 : u < 1)
    (hv : 0 < v) (hv1 : v < 1) :
    0 < coord u ∧ coord u < 1/5 ∧ 0 < inner u v ∧ inner u v < 1/5 ∧
    3*coord u/(1-2*coord u) = u := by
  sorry

theorem chart_link (u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
    (1-2*inner v u)*coord u - (1-2*inner u v)*coord v = inner u v - inner v u := by
  sorry

theorem chart_affine (u v : ℝ) (hu : 0 < u) (hu1 : u < 1) (hv : 0 < v) (hv1 : v < 1) :
    0 < slope (inner u v) (inner v u) ∧
    coord u*(1-2*coord u) = slope (inner u v) (inner v u)*coord u + 2*inner u v/5 := by
  sorry

theorem rational_middle (s t a b c d e r : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hm : a*s+b*t = r) (hl : d*s-c*t = e) :
    0 < a*c+b*d ∧ (c*r+b*e)/(a*c+b*d) = s ∧ (d*r-a*e)/(a*c+b*d) = t := by
  sorry

theorem recover_centers (u v L R : ℝ) (hu : 0 < u) (hu1 : u < 1)
    (hv : 0 < v) (hv1 : v < 1) (hL : 0 < L) (hR : 0 < R)
    (hm : L*(coord u*(1-2*coord u)) + R*(coord v*(1-2*coord v)) = 1) :
    let k := inner u v
    let l := inner v u
    let a := L * slope k l
    let b := R * slope l k
    let c := 1-2*k
    let d := 1-2*l
    let r := 1-2*(L*k + R*l)/5
    let s := (c*r+b*(k-l))/(a*c+b*d)
    let t := (d*r-a*(k-l))/(a*c+b*d)
    0 < a*c+b*d ∧ 3*s/(1-2*s) = u ∧ 3*t/(1-2*t) = v := by
  sorry

end SixCycleChallenge
