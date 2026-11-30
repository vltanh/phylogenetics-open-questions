import SixCycle.Defs

namespace SixCycle

theorem half_u_identity (m p q r : ℝ) :
    (halfU m p q r + 3*halfT m p q r)*q*(1-r) =
      4*halfT m p q r*(2*q+3) := by
  unfold halfU halfT
  ring

theorem half_w_identity (m p q r : ℝ) :
    (halfW m p q r + 3*halfT m p q r)*q*(1-p) =
      4*halfT m p q r*(2*q+3) := by
  unfold halfW halfT
  ring

theorem half_mass_identity (m p q r : ℝ) :
    16*halfT m p q r*m*(2*q+3)^2 =
      3*(halfU m p q r+3*halfT m p q r)*
        (halfW m p q r+3*halfT m p q r)*q := by
  unfold halfU halfW halfT
  ring

theorem half_r_change (m p q r mm pp qq rr : ℝ)
    (ha : HalfValid m p q r) (hb : HalfValid mm pp qq rr)
    (hu : halfU m p q r = halfU mm pp qq rr)
    (ht : halfT m p q r = halfT mm pp qq rr) :
    qq*(2*q+3)*(rr-r) = 3*(1-r)*(qq-q) := by
  have e1 := half_u_identity m p q r
  have e2 := half_u_identity mm pp qq rr
  rw [← hu, ← ht] at e2
  rcases ha with ⟨hm,hp,hp1,hq,hq1,hr,hr1⟩
  have hT : 0 < halfT m p q r := by unfold halfT; positivity
  have hU : 0 < halfU m p q r := by unfold halfU; positivity
  have hh : halfU m p q r + 3*halfT m p q r ≠ 0 := by positivity
  have heq : (halfU m p q r+3*halfT m p q r) *
      (qq*(1-rr)*(2*q+3)-q*(1-r)*(2*qq+3)) = 0 := by
    linear_combination (2*q+3)*e2 - (2*qq+3)*e1
  have hz : qq*(1-rr)*(2*q+3) = q*(1-r)*(2*qq+3) := by
    exact sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_left hh)
  nlinarith [hz]

theorem half_p_change (m p q r mm pp qq rr : ℝ)
    (ha : HalfValid m p q r) (hb : HalfValid mm pp qq rr)
    (hw : halfW m p q r = halfW mm pp qq rr)
    (ht : halfT m p q r = halfT mm pp qq rr) :
    qq*(2*q+3)*(pp-p) = 3*(1-p)*(qq-q) := by
  have e1 := half_w_identity m p q r
  have e2 := half_w_identity mm pp qq rr
  rw [← hw, ← ht] at e2
  rcases ha with ⟨hm,hp,hp1,hq,hq1,hr,hr1⟩
  have hT : 0 < halfT m p q r := by unfold halfT; positivity
  have hW : 0 < halfW m p q r := by unfold halfW; positivity
  have hh : halfW m p q r + 3*halfT m p q r ≠ 0 := by positivity
  have heq : (halfW m p q r+3*halfT m p q r) *
      (qq*(1-pp)*(2*q+3)-q*(1-p)*(2*qq+3)) = 0 := by
    linear_combination (2*q+3)*e2 - (2*qq+3)*e1
  have hz : qq*(1-pp)*(2*q+3) = q*(1-p)*(2*qq+3) := by
    exact sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_left hh)
  nlinarith [hz]

theorem half_m_change (m p q r mm pp qq rr : ℝ)
    (hu : halfU m p q r = halfU mm pp qq rr)
    (hw : halfW m p q r = halfW mm pp qq rr)
    (ht : halfT m p q r = halfT mm pp qq rr) :
    16*halfT m p q r*(mm-m)*(2*q+3)^2*(2*qq+3)^2 =
      3*(halfU m p q r+3*halfT m p q r)*
        (halfW m p q r+3*halfT m p q r)*
        (qq-q)*(9-4*q*qq) := by
  have e1 := half_mass_identity m p q r
  have e2 := half_mass_identity mm pp qq rr
  rw [← hu, ← hw, ← ht] at e2
  linear_combination (2*q+3)^2 * e2 - (2*qq+3)^2 * e1

theorem half_strict_order (m p q r mm pp qq rr : ℝ)
    (ha : HalfValid m p q r) (hb : HalfValid mm pp qq rr)
    (hu : halfU m p q r = halfU mm pp qq rr)
    (hw : halfW m p q r = halfW mm pp qq rr)
    (ht : halfT m p q r = halfT mm pp qq rr)
    (hq : q < qq) : p < pp ∧ r < rr ∧ m < mm := by
  rcases ha with ⟨hm,hp,hp1,hq0,hq1,hr,hr1⟩
  rcases hb with ⟨hmm,hpp,hpp1,hqq,hqq1,hrr,hrr1⟩
  have hvalid1 : HalfValid m p q r := ⟨hm,hp,hp1,hq0,hq1,hr,hr1⟩
  have hvalid2 : HalfValid mm pp qq rr := ⟨hmm,hpp,hpp1,hqq,hqq1,hrr,hrr1⟩
  have eP := half_p_change m p q r mm pp qq rr hvalid1 hvalid2 hw ht
  have eR := half_r_change m p q r mm pp qq rr hvalid1 hvalid2 hu ht
  have eM := half_m_change m p q r mm pp qq rr hu hw ht
  have hT : 0 < halfT m p q r := by unfold halfT; positivity
  have hU : 0 < halfU m p q r := by unfold halfU; positivity
  have hW : 0 < halfW m p q r := by unfold halfW; positivity
  have hmid : 0 < 9 - 4*q*qq := by nlinarith [mul_lt_mul_of_pos_right hq1 hqq]
  have hfac : 0 < qq*(2*q+3) := by positivity
  have hpinc : 0 < pp-p := by
    have hright : 0 < 3*(1-p)*(qq-q) := by positivity
    have hleft : 0 < qq*(2*q+3)*(pp-p) := by rw [eP]; exact hright
    by_contra hn
    have hnon : pp-p ≤ 0 := le_of_not_gt hn
    have hbad := mul_nonpos_of_nonneg_of_nonpos hfac.le hnon
    nlinarith
  have hrinc : 0 < rr-r := by
    have hright : 0 < 3*(1-r)*(qq-q) := by positivity
    have hleft : 0 < qq*(2*q+3)*(rr-r) := by rw [eR]; exact hright
    by_contra hn
    have hnon : rr-r ≤ 0 := le_of_not_gt hn
    have hbad := mul_nonpos_of_nonneg_of_nonpos hfac.le hnon
    nlinarith
  have hminc : 0 < mm-m := by
    have hfactor : 0 < 16*halfT m p q r*(2*q+3)^2*(2*qq+3)^2 := by
      positivity
    have hright : 0 < 3*(halfU m p q r+3*halfT m p q r)*
        (halfW m p q r+3*halfT m p q r)*(qq-q)*(9-4*q*qq) := by
      positivity
    have hleft : 0 < 16*halfT m p q r*(mm-m)*(2*q+3)^2*(2*qq+3)^2 := by
      rw [eM]; exact hright
    by_contra hn
    have hnon : mm-m ≤ 0 := le_of_not_gt hn
    have hbad := mul_nonpos_of_nonneg_of_nonpos hfactor.le hnon
    nlinarith
  exact ⟨by linarith,by linarith,by linarith⟩

theorem half_same_middle (m p q r mm pp qq rr : ℝ)
    (ha : HalfValid m p q r) (hb : HalfValid mm pp qq rr)
    (hu : halfU m p q r = halfU mm pp qq rr)
    (hw : halfW m p q r = halfW mm pp qq rr)
    (ht : halfT m p q r = halfT mm pp qq rr)
    (hq : q = qq) : m = mm ∧ p = pp ∧ r = rr := by
  have ep := half_p_change m p q r mm pp qq rr ha hb hw ht
  have er := half_r_change m p q r mm pp qq rr ha hb hu ht
  have em := half_m_change m p q r mm pp qq rr hu hw ht
  rcases ha with ⟨hm,hp,hp1,hq0,hq1,hr,hr1⟩
  rcases hb with ⟨hmm,hpp,hpp1,hqq,hqq1,hrr,hrr1⟩
  have hT : 0 < halfT m p q r := by unfold halfT; positivity
  rw [← hq] at ep er em
  have hden : 0 < q*(2*q+3) := by positivity
  have hpEq : pp = p := by nlinarith [ep]
  have hrEq : rr = r := by nlinarith [er]
  have hmEq : mm = m := by
    have hfactor : 0 < 16*halfT m p q r*(2*q+3)^4 := by positivity
    nlinarith [em]
  exact ⟨hmEq.symm,hpEq.symm,hrEq.symm⟩

theorem six_positive (g x1 x2 x3 x4 : ℝ) (h : GoodSix g x1 x2 x3 x4) :
    0 < obsA g x1 x2 x3 x4 ∧ 0 < obsC g x1 x2 x3 x4 ∧
    0 < obsG g x1 x2 x3 x4 ∧ 0 < obsD g x1 x2 x3 x4 ∧
    0 < obsJ g x1 x2 x3 x4 ∧ 0 < obsI g x1 x2 x3 x4 := by
  rcases h with ⟨hg,hg1,hx1,hx11,hx2,hx21,hx3,hx31,hx4,hx41⟩
  unfold obsA obsC obsG obsD obsJ obsI halfU halfW halfT
  exact ⟨by positivity, by positivity, by positivity,
         by positivity, by positivity, by positivity⟩

theorem six_injective (g x1 x2 x3 x4 g' y1 y2 y3 y4 : ℝ)
    (ha : GoodSix g x1 x2 x3 x4) (hb : GoodSix g' y1 y2 y3 y4)
    (hA : obsA g x1 x2 x3 x4 = obsA g' y1 y2 y3 y4)
    (hC : obsC g x1 x2 x3 x4 = obsC g' y1 y2 y3 y4)
    (hG : obsG g x1 x2 x3 x4 = obsG g' y1 y2 y3 y4)
    (hD : obsD g x1 x2 x3 x4 = obsD g' y1 y2 y3 y4)
    (hJ : obsJ g x1 x2 x3 x4 = obsJ g' y1 y2 y3 y4)
    (hI : obsI g x1 x2 x3 x4 = obsI g' y1 y2 y3 y4) :
    g=g' ∧ x1=y1 ∧ x2=y2 ∧ x3=y3 ∧ x4=y4 := by
  rcases ha with ⟨hg,hg1,hx1,hx11,hx2,hx21,hx3,hx31,hx4,hx41⟩
  rcases hb with ⟨hg',hg1',hy1,hy11,hy2,hy21,hy3,hy31,hy4,hy41⟩
  have hl : HalfValid g x1 x2 x3 := ⟨hg,hx1,hx11,hx2,hx21,hx3,hx31⟩
  have hl' : HalfValid g' y1 y2 y3 := ⟨hg',hy1,hy11,hy2,hy21,hy3,hy31⟩
  have hr : HalfValid (1-g) x2 x3 x4 :=
    ⟨by linarith,hx2,hx21,hx3,hx31,hx4,hx41⟩
  have hr' : HalfValid (1-g') y2 y3 y4 :=
    ⟨by linarith,hy2,hy21,hy3,hy31,hy4,hy41⟩
  by_cases hq : x2=y2
  · have hleft := half_same_middle g x1 x2 x3 g' y1 y2 y3
        hl hl' hJ hI hD hq
    rcases hleft with ⟨hgg,h11,h33⟩
    have hright := half_same_middle (1-g) x2 x3 x4 (1-g') y2 y3 y4
      hr hr' hA hC hG h33
    exact ⟨hgg,h11,hq,h33,hright.2.2⟩
  · rcases lt_or_gt_of_ne hq with hlt | hgt
    · have left := half_strict_order g x1 x2 x3 g' y1 y2 y3
        hl hl' hJ hI hD hlt
      have right := half_strict_order (1-g) x2 x3 x4 (1-g') y2 y3 y4
        hr hr' hA hC hG left.2.1
      linarith [left.2.2,right.2.2]
    · have left := half_strict_order g' y1 y2 y3 g x1 x2 x3
        hl' hl hJ.symm hI.symm hD.symm hgt
      have right := half_strict_order (1-g') y2 y3 y4 (1-g) x2 x3 x4
        hr' hr hA.symm hC.symm hG.symm left.2.1
      linarith [left.2.2,right.2.2]

theorem center_polynomial (u v : ℝ) (hu : 0 < u) (hu1 : u < 1)
    (hv : 0 < v) (hv1 : v < 1) :
    poly (centerR u v) (centerS u v) (u*v) = 0 := by
  have h1 : u*(1-v) ≠ 0 := by positivity
  have h2 : v*(1-u) ≠ 0 := by positivity
  unfold poly centerR centerS
  field_simp [h1,h2]
  ring

theorem six_middle_quadratic (g x1 x2 x3 x4 : ℝ) (h : GoodSix g x1 x2 x3 x4) :
    poly (obsJ g x1 x2 x3 x4 / obsD g x1 x2 x3 x4)
      (obsC g x1 x2 x3 x4 / obsG g x1 x2 x3 x4)
      (x2*x3) = 0 := by
  rcases h with ⟨hg,hg1,hx1,hx11,hx2,hx21,hx3,hx31,hx4,hx41⟩
  have hD : obsD g x1 x2 x3 x4 ≠ 0 := by
    unfold obsD halfT; positivity
  have hG : obsG g x1 x2 x3 x4 ≠ 0 := by
    unfold obsG halfT; positivity
  have hratio1 : obsJ g x1 x2 x3 x4 / obsD g x1 x2 x3 x4 =
      centerR x2 x3 := by
    unfold obsJ obsD halfU halfT centerR
    field_simp [hD]
    ring
  have hratio2 : obsC g x1 x2 x3 x4 / obsG g x1 x2 x3 x4 =
      centerS x2 x3 := by
    unfold obsC obsG halfW halfT centerS
    field_simp [hG]
    ring
  rw [hratio1,hratio2]
  exact center_polynomial x2 x3 hx2 hx21 hx3 hx31

theorem flip_involution (u : ℝ) (hu : 0 < u) (hu1 : u < 1) : flip (flip u) = u := by
  have h1 : 2*u+3 ≠ 0 := by positivity
  have h2 : 2*(3*(1-u)/(2*u+3))+3 ≠ 0 := by
    apply ne_of_gt
    have hp : 0 < 3*(1-u)/(2*u+3) := by positivity
    linarith
  unfold flip
  field_simp [h1,h2]
  ring

theorem other_middle_root (u v : ℝ) (hu : 0 < u) (hu1 : u < 1)
    (hv : 0 < v) (hv1 : v < 1) :
    poly (centerR u v) (centerS u v) (flip u * flip v) = 0 := by
  have h1 : u*(1-v) ≠ 0 := by positivity
  have h2 : v*(1-u) ≠ 0 := by positivity
  have h3 : 2*u+3 ≠ 0 := by positivity
  have h4 : 2*v+3 ≠ 0 := by positivity
  unfold poly centerR centerS flip
  field_simp [h1,h2,h3,h4]
  ring

end SixCycle
