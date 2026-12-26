import Mathlib

open Filter Set
open scoped Topology
noncomputable section

namespace YuleFitChallenge

def g (x z : ℝ) : ℝ := z / (1 + x * (1-z))
def d (q t : ℝ) : ℝ := 1 - (1-q)*t
def w (q rho t : ℝ) : ℝ := (q / d q t) ^ rho

theorem thin_kernel (x q z : ℝ) (hx : 0 ≤ x) (hq : 0 < q) (hq1 : q ≤ 1)
    (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    g x (1-q+q*z) - g x (1-q) =
      (q*(1+x)/(1+q*x))*g (q*x) z := by
  have h1 : 0 < 1 + x*q := by positivity
  have h2 : 0 < 1 + q*x*(1-z) := by
    have h : 0 ≤ q*x*(1-z) := mul_nonneg (mul_nonneg hq.le hx) (sub_nonneg.mpr hz1)
    linarith
  have h3 : 1 + x*(1-(1-q+q*z)) = 1 + q*x*(1-z) := by ring
  have h4 : 1 + x*(1-(1-q)) = 1 + x*q := by ring
  unfold g
  rw [h3, h4]
  field_simp [h1.ne', h2.ne', show 1+q*x ≠ 0 by positivity]
  <;> ring

theorem den_bounds (q t : ℝ) (hq : 0 < q) (hq1 : q ≤ 1)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) : q ≤ d q t ∧ d q t ≤ 1 := by
  unfold d
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr hq1) (sub_nonneg.mpr ht1)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hq1) ht]

theorem inverse_cutoff (q t : ℝ) (hq : 0 < q) (hq1 : q ≤ 1)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    (q*t/d q t)/(q*t/d q t + q*(1-q*t/d q t)) = t := by
  have hd : 0 < d q t := lt_of_lt_of_le hq (den_bounds q t hq hq1 ht ht1).1
  have he : q*t/d q t + q*(1-q*t/d q t) = q/d q t := by
    field_simp [hd.ne']
    <;> unfold d <;> ring
  rw [he]
  field_simp [hq.ne', hd.ne']
  <;> ring

theorem density_identity (q rho t : ℝ) (hq : 0 < q) (hq1 : q ≤ 1)
    (ht : 0 < t) (ht1 : t ≤ 1) :
    rho * (q*t/d q t) ^ (rho-1) * (q/(d q t)^2) * d q t =
      rho * t^(rho-1) * w q rho t := by
  have hd : 0 < d q t := lt_of_lt_of_le hq (den_bounds q t hq hq1 ht.le ht1).1
  have hqd : 0 < q/d q t := div_pos hq hd
  have he : q*t/d q t = t*(q/d q t) := by ring
  have hr : (q/d q t)^rho = (q/d q t)^(rho-1)*(q/d q t) := calc
    (q/d q t)^rho = (q/d q t)^((rho-1)+1) := by congr 1 <;> ring
    _ = (q/d q t)^(rho-1)*(q/d q t) := by rw [Real.rpow_add hqd, Real.rpow_one]
  unfold w
  rw [he, Real.mul_rpow ht.le hqd.le, hr]
  field_simp [hd.ne']
  <;> ring

theorem atom_identity (q rho t : ℝ) (hq : 0 < q) (hq1 : q ≤ 1)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    (q*t/d q t)^rho * d q t = t^rho * (d q t * w q rho t) := by
  have hd : 0 < d q t := lt_of_lt_of_le hq (den_bounds q t hq hq1 ht ht1).1
  have he : q*t/d q t = t*(q/d q t) := by ring
  unfold w
  rw [he, Real.mul_rpow ht (div_nonneg hq.le hd.le)]
  ring

theorem weight_bounds (q rho b t : ℝ) (hq : 0 < q) (hq1 : q ≤ 1)
    (hrho : 0 < rho) (hb : 0 ≤ b) (hbt : b ≤ t) (ht1 : t ≤ 1) :
    0 < d q b * w q rho b ∧ d q b * w q rho b ≤ w q rho t ∧ w q rho t ≤ 1 := by
  have hb1 : b ≤ 1 := hbt.trans ht1
  have ht : 0 ≤ t := hb.trans hbt
  obtain ⟨hqb, hbupper⟩ := den_bounds q b hq hq1 hb hb1
  obtain ⟨hqt, htupper⟩ := den_bounds q t hq hq1 ht ht1
  have hdb : 0 < d q b := hq.trans_le hqb
  have hdt : 0 < d q t := hq.trans_le hqt
  have hdle : d q t ≤ d q b := by
    unfold d
    nlinarith [mul_nonneg (sub_nonneg.mpr hq1) (sub_nonneg.mpr hbt)]
  have hbase : q/d q b ≤ q/d q t :=
    (div_le_div_iff₀ hdb hdt).2 (mul_le_mul_of_nonneg_left hdle hq.le)
  have hwpos : 0 < w q rho b := Real.rpow_pos_of_pos (div_pos hq hdb) _
  have hwle : w q rho b ≤ w q rho t :=
    Real.rpow_le_rpow (div_nonneg hq.le hdb.le) hbase hrho.le
  refine ⟨mul_pos hdb hwpos, ?_, ?_⟩
  · calc
      d q b * w q rho b ≤ 1 * w q rho b := mul_le_mul_of_nonneg_right hbupper hwpos.le
      _ ≤ w q rho t := by simpa using hwle
  · exact Real.rpow_le_one (div_nonneg hq.le hdt.le) ((div_le_iff₀ hdt).2 (by simpa using hqt)) hrho.le

theorem sharp_upper (r p A B : ℝ) (hr : 0 < r) (hr1 : r ≤ 1)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hA0 : 0 ≤ A) (hA : A ≤ p)
    (hB : r^2*(1-p) ≤ B) (hS : 0 < A+B) :
    A/(A+B) - p ≤ (1-r)/(1+r) := by
  have hr2 : 0 < r^2 := sq_pos_of_pos hr
  have hD : 0 < p+r^2*(1-p) := by
    by_cases hp0 : p = 0
    · simp [hp0, hr2]
    · have hpos : 0 < p := lt_of_le_of_ne hp (Ne.symm hp0)
      have hnon : 0 ≤ r^2*(1-p) := mul_nonneg hr2.le (sub_nonneg.mpr hp1)
      linarith
  have hcomp : A/(A+B) ≤ p/(p+r^2*(1-p)) := by
    apply (div_le_div_iff₀ hS hD).2
    have h1 := mul_le_mul_of_nonneg_right hA (mul_nonneg hr2.le (sub_nonneg.mpr hp1))
    have h2 := mul_le_mul_of_nonneg_left hB hp
    nlinarith
  have hden : 0 < 1+r := by linarith
  have hprod : 0 ≤ (1-r)*((1+r)*p-r)^2 := mul_nonneg (sub_nonneg.mpr hr1) (sq_nonneg _)
  have hpoly : (1-r)*(p+r^2*(1-p)) -
      (1+r)*(1-r^2)*p*(1-p) = (1-r)*((1+r)*p-r)^2 := by ring
  have hfrac : p/(p+r^2*(1-p)) - p ≤ (1-r)/(1+r) := by
    have hrew : p/(p+r^2*(1-p)) - p =
        ((1-r^2)*p*(1-p))/(p+r^2*(1-p)) := by
      field_simp [hD.ne']
      <;> ring
    rw [hrew]
    apply (div_le_div_iff₀ hD hden).2
    nlinarith only [hpoly, hprod]
  linarith

theorem reweight_bound (r p A B : ℝ) (hr : 0 < r) (hr1 : r ≤ 1)
    (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hA : r^2*p ≤ A) (hA1 : A ≤ p)
    (hB : r^2*(1-p) ≤ B) (hB1 : B ≤ 1-p) (hS : 0 < A+B) :
    |A/(A+B)-p| ≤ (1-r)/(1+r) := by
  have hA0 : 0 ≤ A := (mul_nonneg (sq_nonneg _) hp).trans hA
  have hB0 : 0 ≤ B := (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hp1)).trans hB
  have hu := sharp_upper r p A B hr hr1 hp hp1 hA0 hA1 hB hS
  have hswap : 0 < B+A := by linarith
  have hswaplow : r^2*(1-(1-p)) ≤ A := by simpa only [sub_sub_cancel] using hA
  have hl := sharp_upper r (1-p) B A hr hr1 (sub_nonneg.mpr hp1)
    (by linarith) hB0 hB1 hswaplow hswap
  have hcompl : B/(B+A) = 1-A/(A+B) := by
    rw [add_comm B A]
    field_simp [hS.ne']
    <;> ring
  rw [hcompl] at hl
  exact abs_le.mpr ⟨by linarith, hu⟩

theorem no_log_fit (c rho sigma b C : ℝ) (hc : 0 < c) (hc1 : c < 1)
    (hrho : 0 < rho) (hsigma : 0 < sigma) (hb : 0 ≤ b) (hb1 : b < 1) :
    ¬ ∀ t : ℝ, b < t → t < 1 →
      C + (rho-sigma)*Real.log t - rho*Real.log (1-c*t) = 0 := by
  intro hfit
  have slope : ∀ t : ℝ, b < t → t < 1 → rho = sigma*(1-c*t) := by
    intro t hbt ht1
    have ht : 0 < t := lt_of_le_of_lt hb hbt
    have hd : 0 < 1-c*t := by
      nlinarith [mul_pos hc (sub_pos.mpr ht1)]
    have hlin : HasDerivAt (fun u : ℝ => 1-c*u) (-c) t := by
      simpa only [id_eq, mul_one] using ((hasDerivAt_id t).const_mul c).const_sub 1
    have hlog : HasDerivAt (fun u : ℝ => Real.log (1-c*u))
        ((1-c*t)⁻¹ * (-c)) t := by
      exact (Real.hasDerivAt_log (x := 1-c*t) hd.ne').comp t hlin
    have hder : HasDerivAt (fun u : ℝ =>
        C+(rho-sigma)*Real.log u-rho*Real.log (1-c*u))
        ((rho-sigma)/t+rho*c/(1-c*t)) t := by
      convert ((hasDerivAt_const t C).add
        ((Real.hasDerivAt_log ht.ne').const_mul (rho-sigma))).sub
        (hlog.const_mul rho) using 1 <;> ring
    have hz : HasDerivAt (fun u : ℝ =>
        C+(rho-sigma)*Real.log u-rho*Real.log (1-c*u)) 0 t := by
      apply (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq
      filter_upwards [Ioo_mem_nhds hbt ht1] with u hu
      exact hfit u hu.1 hu.2
    have he := hder.unique hz
    have hcleared : (rho-sigma)*(1-c*t) + rho*c*t = 0 := by
      generalize 1-c*t = d at hd he ⊢
      calc
        _ = ((rho-sigma)/t + rho*c/d) * (t*d) := by
          field_simp [ht.ne', hd.ne']
        _ = 0 := by rw [he, zero_mul]
    nlinarith only [hcleared]
  let t₁ := (2*b+1)/3
  let t₂ := (b+2)/3
  have h1 := slope t₁ (by dsimp [t₁]; linarith) (by dsimp [t₁]; linarith)
  have h2 := slope t₂ (by dsimp [t₂]; linarith) (by dsimp [t₂]; linarith)
  have hlt : t₁ < t₂ := by dsimp [t₁,t₂]; linarith
  have hpos := mul_pos (mul_pos hsigma hc) (sub_pos.mpr hlt)
  nlinarith only [h1,h2,hpos]

end YuleFitChallenge
