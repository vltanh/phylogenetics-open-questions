import SixCycle.Main

namespace SixCycleChallenge
open SixCycle

theorem half_u_identity (m p q r : ℝ) :
    (halfU m p q r + 3*halfT m p q r)*q*(1-r) =
      4*halfT m p q r*(2*q+3) := by
  exact SixCycle.half_u_identity m p q r

theorem half_w_identity (m p q r : ℝ) :
    (halfW m p q r + 3*halfT m p q r)*q*(1-p) =
      4*halfT m p q r*(2*q+3) := by
  exact SixCycle.half_w_identity m p q r

theorem half_mass_identity (m p q r : ℝ) :
    16*halfT m p q r*m*(2*q+3)^2 =
      3*(halfU m p q r+3*halfT m p q r)*
        (halfW m p q r+3*halfT m p q r)*q := by
  exact SixCycle.half_mass_identity m p q r

theorem half_r_change (m p q r mm pp qq rr : ℝ)
    (ha : HalfValid m p q r) (hb : HalfValid mm pp qq rr)
    (hu : halfU m p q r = halfU mm pp qq rr)
    (ht : halfT m p q r = halfT mm pp qq rr) :
    qq*(2*q+3)*(rr-r) = 3*(1-r)*(qq-q) := by
  exact SixCycle.half_r_change m p q r mm pp qq rr ha hb hu ht

theorem half_p_change (m p q r mm pp qq rr : ℝ)
    (ha : HalfValid m p q r) (hb : HalfValid mm pp qq rr)
    (hw : halfW m p q r = halfW mm pp qq rr)
    (ht : halfT m p q r = halfT mm pp qq rr) :
    qq*(2*q+3)*(pp-p) = 3*(1-p)*(qq-q) := by
  exact SixCycle.half_p_change m p q r mm pp qq rr ha hb hw ht

theorem half_m_change (m p q r mm pp qq rr : ℝ)
    (hu : halfU m p q r = halfU mm pp qq rr)
    (hw : halfW m p q r = halfW mm pp qq rr)
    (ht : halfT m p q r = halfT mm pp qq rr) :
    16*halfT m p q r*(mm-m)*(2*q+3)^2*(2*qq+3)^2 =
      3*(halfU m p q r+3*halfT m p q r)*
        (halfW m p q r+3*halfT m p q r)*
        (qq-q)*(9-4*q*qq) := by
  exact SixCycle.half_m_change m p q r mm pp qq rr hu hw ht

theorem half_strict_order (m p q r mm pp qq rr : ℝ)
    (ha : HalfValid m p q r) (hb : HalfValid mm pp qq rr)
    (hu : halfU m p q r = halfU mm pp qq rr)
    (hw : halfW m p q r = halfW mm pp qq rr)
    (ht : halfT m p q r = halfT mm pp qq rr)
    (hq : q < qq) : p < pp ∧ r < rr ∧ m < mm := by
  exact SixCycle.half_strict_order m p q r mm pp qq rr ha hb hu hw ht hq

theorem half_same_middle (m p q r mm pp qq rr : ℝ)
    (ha : HalfValid m p q r) (hb : HalfValid mm pp qq rr)
    (hu : halfU m p q r = halfU mm pp qq rr)
    (hw : halfW m p q r = halfW mm pp qq rr)
    (ht : halfT m p q r = halfT mm pp qq rr)
    (hq : q = qq) : m = mm ∧ p = pp ∧ r = rr := by
  exact SixCycle.half_same_middle m p q r mm pp qq rr ha hb hu hw ht hq

theorem six_positive (g x1 x2 x3 x4 : ℝ) (h : GoodSix g x1 x2 x3 x4) :
    0 < obsA g x1 x2 x3 x4 ∧ 0 < obsC g x1 x2 x3 x4 ∧
    0 < obsG g x1 x2 x3 x4 ∧ 0 < obsD g x1 x2 x3 x4 ∧
    0 < obsJ g x1 x2 x3 x4 ∧ 0 < obsI g x1 x2 x3 x4 := by
  exact SixCycle.six_positive g x1 x2 x3 x4 h

theorem six_injective (g x1 x2 x3 x4 g' y1 y2 y3 y4 : ℝ)
    (ha : GoodSix g x1 x2 x3 x4) (hb : GoodSix g' y1 y2 y3 y4)
    (hA : obsA g x1 x2 x3 x4 = obsA g' y1 y2 y3 y4)
    (hC : obsC g x1 x2 x3 x4 = obsC g' y1 y2 y3 y4)
    (hG : obsG g x1 x2 x3 x4 = obsG g' y1 y2 y3 y4)
    (hD : obsD g x1 x2 x3 x4 = obsD g' y1 y2 y3 y4)
    (hJ : obsJ g x1 x2 x3 x4 = obsJ g' y1 y2 y3 y4)
    (hI : obsI g x1 x2 x3 x4 = obsI g' y1 y2 y3 y4) :
    g=g' ∧ x1=y1 ∧ x2=y2 ∧ x3=y3 ∧ x4=y4 := by
  exact SixCycle.six_injective g x1 x2 x3 x4 g' y1 y2 y3 y4 ha hb hA hC hG hD hJ hI

theorem center_polynomial (u v : ℝ) (hu : 0 < u) (hu1 : u < 1)
    (hv : 0 < v) (hv1 : v < 1) :
    poly (centerR u v) (centerS u v) (u*v) = 0 := by
  exact SixCycle.center_polynomial u v hu hu1 hv hv1

theorem six_middle_quadratic (g x1 x2 x3 x4 : ℝ) (h : GoodSix g x1 x2 x3 x4) :
    poly (obsJ g x1 x2 x3 x4 / obsD g x1 x2 x3 x4)
      (obsC g x1 x2 x3 x4 / obsG g x1 x2 x3 x4)
      (x2*x3) = 0 := by
  exact SixCycle.six_middle_quadratic g x1 x2 x3 x4 h

theorem flip_involution (u : ℝ) (hu : 0 < u) (hu1 : u < 1) : flip (flip u) = u := by
  exact SixCycle.flip_involution u hu hu1

theorem other_middle_root (u v : ℝ) (hu : 0 < u) (hu1 : u < 1)
    (hv : 0 < v) (hv1 : v < 1) :
    poly (centerR u v) (centerS u v) (flip u * flip v) = 0 := by
  exact SixCycle.other_middle_root u v hu hu1 hv hv1

end SixCycleChallenge
