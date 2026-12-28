import RatioCrossings.Asymptotics

noncomputable section
open Set Filter
open scoped Topology
namespace RatioCrossings

def entropy (x : ℝ) : ℝ := x*Real.tanh x - Real.log (Real.cosh x)
def defect (a b x : ℝ) : ℝ := x*speed a b x - transport a b x

def auxiliary (a b x : ℝ) : ℝ := x*curvature a b x/speed a b x
def auxiliaryPrime (a b x : ℝ) : ℝ :=
  (curvature a b x + x*curvatureSlope a b x)/speed a b x -
    x*(curvature a b x)^2/(speed a b x)^2
def auxiliarySecond (a b x : ℝ) : ℝ :=
  (2*curvatureSlope a b x + x*curvatureSecond a b x)/speed a b x -
    (2*(curvature a b x)^2 + 3*x*curvature a b x*curvatureSlope a b x)/(speed a b x)^2 +
      2*x*(curvature a b x)^3/(speed a b x)^3

def elasticityPrime (a b x : ℝ) : ℝ :=
  (speed a b x/transport a b x)*(auxiliary a b x-(elasticity a b x-1))
def elasticitySecond (a b x : ℝ) : ℝ :=
  (curvature a b x/transport a b x-(speed a b x)^2/(transport a b x)^2)*
    (auxiliary a b x-(elasticity a b x-1)) +
      (speed a b x/transport a b x)*(auxiliaryPrime a b x-elasticityPrime a b x)

lemma speed_pos {a b : ℝ} (h : Admissible a b) (x : ℝ) : 0 < speed a b x := by
  dsimp [speed]
  apply div_pos
  · linarith [curve_derivative_lower (admissible_bounds h).1 x, h.2.2]
  · linarith [curve_derivative_lower h.1 (transport a b x), (admissible_bounds h).2.1]

lemma entropy_hasDerivAt (x : ℝ) :
    HasDerivAt entropy (x*(1-(Real.tanh x)^2)) x := by
  have hl := (Real.hasDerivAt_cosh x).log (ne_of_gt (Real.cosh_pos x))
  convert ((hasDerivAt_id x).mul (hasDerivAt_tanh x)).sub hl using 1
  · rfl
  · simp only [Real.tanh_eq_sinh_div_cosh, id_eq]
    ring

lemma entropy_strictMono : StrictMonoOn entropy (Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici (0:ℝ))
    (fun x _ => (entropy_hasDerivAt x).continuousAt.continuousWithinAt)
  intro x hx
  rw [(entropy_hasDerivAt x).deriv]
  have hx0 : 0 < x := by simpa using hx
  exact mul_pos hx0 (sub_pos.mpr (Real.tanh_sq_lt_one x))

lemma defect_positive {a b : ℝ} (h : Admissible a b) {x : ℝ} (hx : 0 < x) :
    0 < defect a b x := by
  have hy := transport_pos h hx
  have ha := (admissible_bounds h).1
  have hbx : 0 < b*transport a b x := mul_pos h.1 hy
  have hax : 0 < a*x := mul_pos ha hx
  have harg : b*transport a b x < a*x := by
    have hh := mul_lt_mul_of_pos_left (transport_bounds h hx).2 h.1
    have hc : b*((a/b)*x)=a*x := by field_simp [ne_of_gt h.1]
    simpa [hc] using hh
  have hEnt := entropy_strictMono (le_of_lt hbx) (le_of_lt hax) harg
  have hz : 0 < 1+step b (transport a b x) := by
    linarith [(step_transport_bounds h hx).1]
  have hid : (1+step b (transport a b x))*defect a b x =
      entropy (a*x)-entropy (b*transport a b x) := by
    have he := transport_equation h x
    dsimp [logCoshCurve] at he
    have hcancel : (1 + step b (transport a b x)) * speed a b x =
        1 + step a x := by
      rw [speed]
      field_simp [ne_of_gt hz]
    calc
      _ = x * (1 + step a x) - (1 + step b (transport a b x)) * transport a b x := by
        unfold defect
        rw [mul_sub, mul_left_comm (1 + step b (transport a b x)) x, hcancel]
      _ = _ := by
        simp only [entropy, step]
        linear_combination -he
  have hh : 0 < (1+step b (transport a b x))*defect a b x := by
    rw [hid]
    exact sub_pos.mpr hEnt
  exact (mul_pos_iff_of_pos_left hz).mp hh

lemma elasticity_gt_one {a b : ℝ} (h : Admissible a b) {x : ℝ} (hx : 0 < x) :
    1 < elasticity a b x := by
  apply (one_lt_div (transport_pos h hx)).mpr
  exact sub_pos.mp (defect_positive h hx)

lemma defect_hasDerivAt {a b : ℝ} (h : Admissible a b) (x : ℝ) :
    HasDerivAt (defect a b) (x*curvature a b x) x := by
  convert ((hasDerivAt_id x).mul (speed_hasDerivAt h x)).sub (hasDerivAt_transport h x) using 1
  · rfl
  · simp only [id_eq]
    ring

lemma auxiliary_hasDerivAt {a b : ℝ} (h : Admissible a b) (x : ℝ) :
    HasDerivAt (auxiliary a b) (auxiliaryPrime a b x) x := by
  convert ((hasDerivAt_id x).mul (curvature_hasDerivAt h x)).div
    (speed_hasDerivAt h x) (ne_of_gt (speed_pos h x)) using 1
  · rfl
  · dsimp [auxiliaryPrime]
    field_simp [ne_of_gt (speed_pos h x)]

lemma auxiliaryPrime_hasDerivAt {a b : ℝ} (h : Admissible a b) (x : ℝ) :
    HasDerivAt (auxiliaryPrime a b) (auxiliarySecond a b x) x := by
  have hu := speed_hasDerivAt h x
  have hH := curvature_hasDerivAt h x
  have hJ := curvatureSlope_hasDerivAt h x
  have hn := (hH.add ((hasDerivAt_id x).mul hJ)).div hu (ne_of_gt (speed_pos h x))
  have hn' := ((hasDerivAt_id x).mul (hH.pow 2)).div (hu.pow 2)
    (pow_ne_zero 2 (ne_of_gt (speed_pos h x)))
  convert hn.sub hn' using 1
  · rfl
  · dsimp [auxiliarySecond]
    field_simp [ne_of_gt (speed_pos h x)]
    ring

lemma auxiliary_critical_certificate {x u H J K : ℝ}
    (hx : 0 < x) (hu : 0 < u) (hH : 0 < H) (hJ : J < 0)
    (hlc : H*K-J^2 < 0) (hcrit : (H+x*J)*u=x*H^2) :
    (2*J+x*K)/u-(2*H^2+3*x*H*J)/u^2+2*x*H^3/u^3 < 0 := by
  have heq : (2*J+x*K)/u-(2*H^2+3*x*H*J)/u^2+2*x*H^3/u^3 =
      x/(H*u)*(H*K-J^2)-x*J^2/(H*u)+x*H*J/u^2 := by
    field_simp [ne_of_gt hu, ne_of_gt hH]
    linear_combination 2*(J*u-H^2)*hcrit
  rw [heq]
  have hfirst : x/(H*u)*(H*K-J^2) < 0 :=
    mul_neg_of_pos_of_neg (div_pos hx (mul_pos hH hu)) hlc
  have hsecond : 0 ≤ x*J^2/(H*u) := by positivity
  have hthird : x*H*J/u^2 < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos hx hH) hJ) (sq_pos_of_pos hu)
  linarith

lemma auxiliary_critical_down {a b : ℝ} (h : Admissible a b) {x : ℝ}
    (hx : 0 < x) (hH : 0 < curvature a b x) (hf : auxiliaryPrime a b x = 0) :
    auxiliarySecond a b x < 0 := by
  have hu := speed_pos h x
  have hJ := curvatureSlope_neg_of_nonneg h hx (le_of_lt hH)
  have hcrit : (curvature a b x+x*curvatureSlope a b x)*speed a b x =
      x*(curvature a b x)^2 := by
    dsimp [auxiliaryPrime] at hf
    field_simp [ne_of_gt hu] at hf
    nlinarith
  obtain ⟨hz0, hz1, hβ, hunit, hu1⟩ := transport_coeff_bounds h hx
  have hlc := curvature_certificate hz0 hz1 hβ hunit hu1 hH
  exact auxiliary_critical_certificate hx hu hH hJ hlc hcrit

lemma auxiliary_peak {a b t : ℝ} (h : Admissible a b) (ht : 0 < t)
    (hHt : curvature a b t=0)
    (hH : ∀ x, 0 < x → x < t → 0 < curvature a b x) :
    ∃ q, 0 < q ∧ q < t ∧
      StrictMonoOn (auxiliary a b) (Icc 0 q) ∧
      (∀ x, q < x → x < t → auxiliaryPrime a b x < 0) := by
  have hc : ContinuousOn (auxiliary a b) (Icc 0 t) :=
    fun x _ => (auxiliary_hasDerivAt h x).continuousAt.continuousWithinAt
  have he : auxiliary a b 0=auxiliary a b t := by simp [auxiliary, hHt]
  obtain ⟨q, hq, hq0⟩ := exists_hasDerivAt_eq_zero ht hc he
    (fun x _ => auxiliary_hasDerivAt h x)
  have hdown : ∀ x ∈ Ioo 0 t, auxiliaryPrime a b x=0 → auxiliarySecond a b x<0 := by
    intro x hx hf
    exact auxiliary_critical_down h hx.1 (hH x hx.1 hx.2) hf
  obtain ⟨hl, hr⟩ := downward_zero_signs (convex_Ioo 0 t)
    (fun x _ => auxiliaryPrime_hasDerivAt h x) hdown hq hq0
  refine ⟨q, hq.1, hq.2, ?_, ?_⟩
  · apply strictMonoOn_of_deriv_pos (convex_Icc 0 q)
      (fun x _ => (auxiliary_hasDerivAt h x).continuousAt.continuousWithinAt)
    intro x hx
    have hx' : 0<x ∧ x<q := by simpa using hx
    rw [(auxiliary_hasDerivAt h x).deriv]
    exact hl x ⟨hx'.1, lt_trans hx'.2 hq.2⟩ hx'.2
  · intro x hqx hxt
    exact hr x ⟨lt_trans hq.1 hqx, hxt⟩ hqx

lemma elasticity_hasDerivAt {a b : ℝ} (h : Admissible a b) {x : ℝ} (hx : 0<x) :
    HasDerivAt (elasticity a b) (elasticityPrime a b x) x := by
  convert ((hasDerivAt_id x).mul (speed_hasDerivAt h x)).div
    (hasDerivAt_transport h x) (ne_of_gt (transport_pos h hx)) using 1
  · rfl
  · dsimp [elasticityPrime, auxiliary, elasticity]
    field_simp [ne_of_gt (transport_pos h hx), ne_of_gt (speed_pos h x)]
    ring

lemma elasticityPrime_hasDerivAt {a b : ℝ} (h : Admissible a b) {x : ℝ} (hx : 0<x) :
    HasDerivAt (elasticityPrime a b) (elasticitySecond a b x) x := by
  have hv := (speed_hasDerivAt h x).div (hasDerivAt_transport h x)
    (ne_of_gt (transport_pos h hx))
  have hg := (auxiliary_hasDerivAt h x).sub ((elasticity_hasDerivAt h hx).sub_const 1)
  convert hv.mul hg using 1
  · rfl
  · dsimp [elasticitySecond]
    field_simp [ne_of_gt (transport_pos h hx)]

lemma elasticityPrime_defect {a b : ℝ} (h : Admissible a b) {x : ℝ} (hx : 0<x) :
    elasticityPrime a b x =
      (x*transport a b x*curvature a b x-speed a b x*defect a b x)/(transport a b x)^2 := by
  dsimp [elasticityPrime, auxiliary, elasticity, defect]
  field_simp [ne_of_gt (transport_pos h hx), ne_of_gt (speed_pos h x)]

lemma elasticityPrime_neg_of_curvature_nonpos {a b : ℝ} (h : Admissible a b)
    {x : ℝ} (hx : 0<x) (hH : curvature a b x ≤ 0) : elasticityPrime a b x < 0 := by
  rw [elasticityPrime_defect h hx]
  apply div_neg_of_neg_of_pos _ (sq_pos_of_pos (transport_pos h hx))
  have hleft : x*transport a b x*curvature a b x ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (le_of_lt (mul_pos hx (transport_pos h hx))) hH
  have hright := mul_pos (speed_pos h x) (defect_positive h hx)
  linarith

/-- Cauchy's mean value theorem is the exact weighted-average step. -/
lemma elasticity_average {a b : ℝ} (h : Admissible a b) {x : ℝ} (hx : 0<x) :
    ∃ c, 0<c ∧ c<x ∧ elasticity a b x-1=auxiliary a b c := by
  obtain ⟨c, hc, he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
    (defect a b) (fun t => t*curvature a b t) hx
    (fun t _ => (defect_hasDerivAt h t).continuousAt.continuousWithinAt)
    (fun t _ => defect_hasDerivAt h t)
    (transport a b) (speed a b)
    (fun t _ => (hasDerivAt_transport h t).continuousAt.continuousWithinAt)
    (fun t _ => hasDerivAt_transport h t)
  have h0 : defect a b 0=0 := by simp [defect, transport_zero h]
  simp only [transport_zero h, h0, sub_zero] at he
  refine ⟨c, hc.1, hc.2, ?_⟩
  dsimp [elasticity, auxiliary, defect] at *
  field_simp [ne_of_gt (transport_pos h hx), ne_of_gt (speed_pos h c)]
  nlinarith

lemma elasticityPrime_pos_before_aux_peak {a b q : ℝ} (h : Admissible a b)
    (hq : 0<q) (hmono : StrictMonoOn (auxiliary a b) (Icc 0 q))
    {x : ℝ} (hx : 0<x) (hxq : x≤q) : 0<elasticityPrime a b x := by
  obtain ⟨c, hc, hcx, he⟩ := elasticity_average h hx
  have hF := hmono ⟨le_of_lt hc, (le_of_lt hcx).trans hxq⟩ ⟨le_of_lt hx, hxq⟩ hcx
  unfold elasticityPrime
  rw [he]
  exact mul_pos (div_pos (speed_pos h x) (transport_pos h hx)) (sub_pos.mpr hF)

lemma elasticitySecond_at_critical {a b : ℝ} (h : Admissible a b) {x : ℝ}
    (hx : 0<x) (he : elasticityPrime a b x=0) :
    elasticitySecond a b x=(speed a b x/transport a b x)*auxiliaryPrime a b x := by
  have hv : speed a b x/transport a b x ≠ 0 :=
    ne_of_gt (div_pos (speed_pos h x) (transport_pos h hx))
  have hg : auxiliary a b x-(elasticity a b x-1)=0 :=
    (mul_eq_zero.mp he).resolve_left hv
  simp [elasticitySecond, hg, he]

/-- The transport elasticity has exactly one peak, proved from its curvature equation. -/
theorem elasticity_unimodal {a b : ℝ} (h : Admissible a b) :
    ∃ p, StrictUnimodal (elasticity a b) p := by
  obtain ⟨t, ht, hHt, hHpos, hHneg⟩ := unique_inflection h
  obtain ⟨q, hq, hqt, hFmono, hFneg⟩ := auxiliary_peak h ht hHt hHpos
  have hEpos := elasticityPrime_pos_before_aux_peak h hq hFmono hq (le_refl q)
  have hEneg := elasticityPrime_neg_of_curvature_nonpos h ht (le_of_eq hHt)
  have hc : ContinuousOn (elasticityPrime a b) (Icc q t) := by
    intro x hx
    exact (elasticityPrime_hasDerivAt h (lt_of_lt_of_le hq hx.1)).continuousAt.continuousWithinAt
  obtain ⟨p, hp, hEp⟩ := intermediate_value_Icc' (le_of_lt hqt) hc
    ⟨le_of_lt hEneg, le_of_lt hEpos⟩
  have hp0 : 0<p := lt_of_lt_of_le hq hp.1
  have hdown : ∀ x ∈ Ioi (0:ℝ), elasticityPrime a b x=0 → elasticitySecond a b x<0 := by
    intro x hx he
    have hqx : q<x := by
      by_contra hh
      have hh' := elasticityPrime_pos_before_aux_peak h hq hFmono hx (le_of_not_gt hh)
      linarith
    have hxt : x<t := by
      by_contra hh
      have htX := le_of_not_gt hh
      have hnon : curvature a b x≤0 := by
        rcases lt_or_eq_of_le htX with hlt | heq
        · exact le_of_lt (hHneg x hlt)
        · simpa [← heq] using le_of_eq hHt
      have hh' := elasticityPrime_neg_of_curvature_nonpos h hx hnon
      linarith
    rw [elasticitySecond_at_critical h hx he]
    exact mul_neg_of_pos_of_neg (div_pos (speed_pos h x) (transport_pos h hx)) (hFneg x hqx hxt)
  obtain ⟨hl, hr⟩ := downward_zero_signs (convex_Ioi (0:ℝ))
    (fun x hx => elasticityPrime_hasDerivAt h hx) hdown hp0 hEp
  refine ⟨p, hp0, ?_, ?_⟩
  · apply strictMonoOn_of_deriv_pos (convex_Ioc 0 p)
      (fun x hx => (elasticity_hasDerivAt h hx.1).continuousAt.continuousWithinAt)
    intro x hx
    have hx' : 0<x ∧ x<p := by simpa using hx
    rw [(elasticity_hasDerivAt h hx'.1).deriv]
    exact hl x hx'.1 hx'.2
  · apply strictAntiOn_of_deriv_neg (convex_Ici p)
      (fun x hx => (elasticity_hasDerivAt h (lt_of_lt_of_le hp0 hx)).continuousAt.continuousWithinAt)
    intro x hx
    have hx' : p<x := by simpa using hx
    rw [(elasticity_hasDerivAt h (lt_trans hp0 hx')).deriv]
    exact hr x (lt_trans hp0 hx') hx'

end RatioCrossings
