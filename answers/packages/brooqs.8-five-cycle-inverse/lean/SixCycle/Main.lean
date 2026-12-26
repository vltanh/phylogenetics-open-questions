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

theorem aggregate_A (g x1 x2 x3 x4 : ℝ) :
    rawSix g x1 x2 x3 x4 0 3 + rawSix g x1 x2 x3 x4 1 2 -
      rawSix g x1 x2 x3 x4 0 2 - rawSix g x1 x2 x3 x4 1 3 =
      obsA g x1 x2 x3 x4 := by
  simp [rawSix, parentMix, splitProb, obsA, halfU]
  ring!

theorem aggregate_B (g x1 x2 x3 x4 : ℝ) :
    rawSix g x1 x2 x3 x4 0 4 + rawSix g x1 x2 x3 x4 1 3 -
      rawSix g x1 x2 x3 x4 0 3 - rawSix g x1 x2 x3 x4 1 4 =
      4*(1-g)*(1-x3)*(x2+x4+3)/3 := by
  simp [rawSix, parentMix, splitProb]
  ring!

theorem aggregate_C (g x1 x2 x3 x4 : ℝ) :
    rawSix g x1 x2 x3 x4 0 5 + rawSix g x1 x2 x3 x4 1 4 -
      rawSix g x1 x2 x3 x4 0 4 - rawSix g x1 x2 x3 x4 1 5 =
      obsC g x1 x2 x3 x4 := by
  simp [rawSix, parentMix, splitProb, obsC, halfW]
  ring!

theorem aggregate_D (g x1 x2 x3 x4 : ℝ) :
    rawSix g x1 x2 x3 x4 1 4 + rawSix g x1 x2 x3 x4 2 3 -
      rawSix g x1 x2 x3 x4 1 3 - rawSix g x1 x2 x3 x4 2 4 =
      obsD g x1 x2 x3 x4 := by
  simp [rawSix, parentMix, splitProb, obsD, halfT]
  ring!

theorem aggregate_E (g x1 x2 x3 x4 : ℝ) :
    rawSix g x1 x2 x3 x4 1 5 + rawSix g x1 x2 x3 x4 2 4 -
      rawSix g x1 x2 x3 x4 1 4 - rawSix g x1 x2 x3 x4 2 5 =
      0 := by
  simp [rawSix, parentMix, splitProb]
  ring!

theorem aggregate_J (g x1 x2 x3 x4 : ℝ) :
    rawSix g x1 x2 x3 x4 0 1 + rawSix g x1 x2 x3 x4 2 5 -
      rawSix g x1 x2 x3 x4 1 5 - rawSix g x1 x2 x3 x4 0 2 =
      obsJ g x1 x2 x3 x4 := by
  simp [rawSix, parentMix, splitProb, obsJ, halfU]
  ring!

theorem aggregate_G (g x1 x2 x3 x4 : ℝ) :
    rawSix g x1 x2 x3 x4 2 5 + rawSix g x1 x2 x3 x4 3 4 -
      rawSix g x1 x2 x3 x4 2 4 - rawSix g x1 x2 x3 x4 3 5 =
      obsG g x1 x2 x3 x4 := by
  simp [rawSix, parentMix, splitProb, obsG, halfT]
  ring!

theorem aggregate_H (g x1 x2 x3 x4 : ℝ) :
    rawSix g x1 x2 x3 x4 0 2 + rawSix g x1 x2 x3 x4 3 5 -
      rawSix g x1 x2 x3 x4 2 5 - rawSix g x1 x2 x3 x4 0 3 =
      4*g*(1-x2)*(x1+x3+3)/3 := by
  simp [rawSix, parentMix, splitProb]
  ring!

theorem aggregate_I (g x1 x2 x3 x4 : ℝ) :
    rawSix g x1 x2 x3 x4 0 3 + rawSix g x1 x2 x3 x4 4 5 -
      rawSix g x1 x2 x3 x4 3 5 - rawSix g x1 x2 x3 x4 0 4 =
      obsI g x1 x2 x3 x4 := by
  simp [rawSix, parentMix, splitProb, obsI, halfW]
  ring!

theorem mass_chart (m p q r : ℝ) (h : HalfValid m p q r) :
    4*halfT m p q r/(halfW m p q r + 3*halfT m p q r) = inner q p ∧
    4*halfT m p q r/(halfU m p q r + 3*halfT m p q r) = inner q r ∧
    m = halfT m p q r/(inner q p*inner q r) * (coord q*(1-2*coord q)) := by
  rcases h with ⟨hm,hp,hp1,hq,hq1,hr,hr1⟩
  unfold inner coord halfT halfU halfW
  refine ⟨?_,?_,?_⟩ <;> field_simp <;> ring

theorem chart_bounds (u v : ℝ) (hu : 0 < u) (hu1 : u < 1)
    (hv : 0 < v) (hv1 : v < 1) :
    0 < coord u ∧ coord u < 1/5 ∧ 0 < inner u v ∧ inner u v < 1/5 ∧
    3*coord u/(1-2*coord u) = u := by
  have ha : 0 < coord u := by unfold coord; positivity
  have hb : coord u < 1/5 := by
    unfold coord
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have hc : 0 < 1-2*coord u := by linarith
  refine ⟨ha,hb,mul_pos (by linarith) ha,?_,?_⟩
  · unfold inner
    nlinarith [mul_pos hv ha]
  · rw [div_eq_iff hc.ne']
    unfold coord
    field_simp
    ring

theorem chart_link (u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
    (1-2*inner v u)*coord u - (1-2*inner u v)*coord v = inner u v - inner v u := by
  unfold inner coord
  field_simp
  ring

theorem chart_affine (u v : ℝ) (hu : 0 < u) (hu1 : u < 1) (hv : 0 < v) (hv1 : v < 1) :
    0 < slope (inner u v) (inner v u) ∧
    coord u*(1-2*coord u) = slope (inner u v) (inner v u)*coord u + 2*inner u v/5 := by
  have ha := (chart_bounds u v hu hu1 hv hv1).2.1
  have hb := (chart_bounds v u hv hv1 hu hu1).2.2.2.1
  have he : slope (inner u v) (inner v u) = 1-2*(coord u+(1-v)/5) := by
    unfold slope
    rw [div_eq_iff (by linarith : 5*(1-2*inner v u) ≠ 0)]
    unfold inner coord
    field_simp
    ring
  rw [he]
  refine ⟨by linarith, ?_⟩
  unfold inner
  ring

theorem rational_middle (s t a b c d e r : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hm : a*s+b*t = r) (hl : d*s-c*t = e) :
    0 < a*c+b*d ∧ (c*r+b*e)/(a*c+b*d) = s ∧ (d*r-a*e)/(a*c+b*d) = t := by
  have hp : 0 < a*c+b*d := by positivity
  rw [← hm,← hl]
  refine ⟨hp, ?_, ?_⟩ <;> rw [div_eq_iff hp.ne'] <;> ring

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
  have h1 := chart_bounds u v hu hu1 hv hv1
  have h2 := chart_bounds v u hv hv1 hu hu1
  have hp := chart_affine u v hu hu1 hv hv1
  have hq := chart_affine v u hv hv1 hu hu1
  rw [hp.2, hq.2] at hm
  have sol := rational_middle (coord u) (coord v) _ _ _ _ _
    (1-2*(L*inner u v + R*inner v u)/5) (mul_pos hL hp.1) (mul_pos hR hq.1)
    (by linarith [h1.2.2.2.1] : 0 < 1-2*inner u v)
    (by linarith [h2.2.2.2.1] : 0 < 1-2*inner v u)
    (by linarith) (chart_link u v hu hv)
  dsimp only
  rw [sol.2.1,sol.2.2]
  exact ⟨sol.1,h1.2.2.2.2,h2.2.2.2.2⟩

end SixCycle
