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

theorem aggregate_A (g x1 x2 x3 x4 : ℝ) :
    rawSix g x1 x2 x3 x4 0 3 + rawSix g x1 x2 x3 x4 1 2 -
      rawSix g x1 x2 x3 x4 0 2 - rawSix g x1 x2 x3 x4 1 3 =
      obsA g x1 x2 x3 x4 := by
  exact SixCycle.aggregate_A g x1 x2 x3 x4

theorem aggregate_B (g x1 x2 x3 x4 : ℝ) :
    rawSix g x1 x2 x3 x4 0 4 + rawSix g x1 x2 x3 x4 1 3 -
      rawSix g x1 x2 x3 x4 0 3 - rawSix g x1 x2 x3 x4 1 4 =
      4*(1-g)*(1-x3)*(x2+x4+3)/3 := by
  exact SixCycle.aggregate_B g x1 x2 x3 x4

theorem aggregate_C (g x1 x2 x3 x4 : ℝ) :
    rawSix g x1 x2 x3 x4 0 5 + rawSix g x1 x2 x3 x4 1 4 -
      rawSix g x1 x2 x3 x4 0 4 - rawSix g x1 x2 x3 x4 1 5 =
      obsC g x1 x2 x3 x4 := by
  exact SixCycle.aggregate_C g x1 x2 x3 x4

theorem aggregate_D (g x1 x2 x3 x4 : ℝ) :
    rawSix g x1 x2 x3 x4 1 4 + rawSix g x1 x2 x3 x4 2 3 -
      rawSix g x1 x2 x3 x4 1 3 - rawSix g x1 x2 x3 x4 2 4 =
      obsD g x1 x2 x3 x4 := by
  exact SixCycle.aggregate_D g x1 x2 x3 x4

theorem aggregate_E (g x1 x2 x3 x4 : ℝ) :
    rawSix g x1 x2 x3 x4 1 5 + rawSix g x1 x2 x3 x4 2 4 -
      rawSix g x1 x2 x3 x4 1 4 - rawSix g x1 x2 x3 x4 2 5 =
      0 := by
  exact SixCycle.aggregate_E g x1 x2 x3 x4

theorem aggregate_J (g x1 x2 x3 x4 : ℝ) :
    rawSix g x1 x2 x3 x4 0 1 + rawSix g x1 x2 x3 x4 2 5 -
      rawSix g x1 x2 x3 x4 1 5 - rawSix g x1 x2 x3 x4 0 2 =
      obsJ g x1 x2 x3 x4 := by
  exact SixCycle.aggregate_J g x1 x2 x3 x4

theorem aggregate_G (g x1 x2 x3 x4 : ℝ) :
    rawSix g x1 x2 x3 x4 2 5 + rawSix g x1 x2 x3 x4 3 4 -
      rawSix g x1 x2 x3 x4 2 4 - rawSix g x1 x2 x3 x4 3 5 =
      obsG g x1 x2 x3 x4 := by
  exact SixCycle.aggregate_G g x1 x2 x3 x4

theorem aggregate_H (g x1 x2 x3 x4 : ℝ) :
    rawSix g x1 x2 x3 x4 0 2 + rawSix g x1 x2 x3 x4 3 5 -
      rawSix g x1 x2 x3 x4 2 5 - rawSix g x1 x2 x3 x4 0 3 =
      4*g*(1-x2)*(x1+x3+3)/3 := by
  exact SixCycle.aggregate_H g x1 x2 x3 x4

theorem aggregate_I (g x1 x2 x3 x4 : ℝ) :
    rawSix g x1 x2 x3 x4 0 3 + rawSix g x1 x2 x3 x4 4 5 -
      rawSix g x1 x2 x3 x4 3 5 - rawSix g x1 x2 x3 x4 0 4 =
      obsI g x1 x2 x3 x4 := by
  exact SixCycle.aggregate_I g x1 x2 x3 x4

theorem mass_chart (m p q r : ℝ) (h : HalfValid m p q r) :
    4*halfT m p q r/(halfW m p q r + 3*halfT m p q r) = inner q p ∧
    4*halfT m p q r/(halfU m p q r + 3*halfT m p q r) = inner q r ∧
    m = halfT m p q r/(inner q p*inner q r) * (coord q*(1-2*coord q)) := by
  exact SixCycle.mass_chart m p q r h

theorem chart_bounds (u v : ℝ) (hu : 0 < u) (hu1 : u < 1)
    (hv : 0 < v) (hv1 : v < 1) :
    0 < coord u ∧ coord u < 1/5 ∧ 0 < inner u v ∧ inner u v < 1/5 ∧
    3*coord u/(1-2*coord u) = u := by
  exact SixCycle.chart_bounds u v hu hu1 hv hv1

theorem chart_link (u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
    (1-2*inner v u)*coord u - (1-2*inner u v)*coord v = inner u v - inner v u := by
  exact SixCycle.chart_link u v hu hv

theorem chart_affine (u v : ℝ) (hu : 0 < u) (hu1 : u < 1) (hv : 0 < v) (hv1 : v < 1) :
    0 < slope (inner u v) (inner v u) ∧
    coord u*(1-2*coord u) = slope (inner u v) (inner v u)*coord u + 2*inner u v/5 := by
  exact SixCycle.chart_affine u v hu hu1 hv hv1

theorem rational_middle (s t a b c d e r : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hm : a*s+b*t = r) (hl : d*s-c*t = e) :
    0 < a*c+b*d ∧ (c*r+b*e)/(a*c+b*d) = s ∧ (d*r-a*e)/(a*c+b*d) = t := by
  exact SixCycle.rational_middle s t a b c d e r ha hb hc hd hm hl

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
  exact SixCycle.recover_centers u v L R hu hu1 hv hv1 hL hR hm

end SixCycleChallenge
