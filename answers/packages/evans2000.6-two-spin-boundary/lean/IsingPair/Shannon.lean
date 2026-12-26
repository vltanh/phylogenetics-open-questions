module
public import IsingPair.Order
import Mathlib.Tactic
public section
namespace IsingPair

theorem convex_phi : ConvexOn ℝ (Set.Icc 0 1) phi := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy a b ha hb hab
  have e := Real.convexOn_mul_log.2 (x:=1+x) (y:=1+y) (show 0≤1+x by linarith [hx.1])
    (show 0≤1+y by linarith [hy.1]) ha hb hab
  have d := Real.convexOn_mul_log.2 (x:=1-x) (y:=1-y) (show 0≤1-x by linarith [hx.2])
    (show 0≤1-y by linarith [hy.2]) ha hb hab
  simp only [smul_eq_mul] at *
  rw [show a*(1+x)+b*(1+y)=1+(a*x+b*y) by linear_combination hab] at e
  rw [show a*(1-x)+b*(1-y)=1-(a*x+b*y) by linear_combination hab] at d
  unfold phi
  linarith

private theorem two_terms (d s : ℝ) (hd : d ≠ 0) :
    (d+s)/4*Real.log ((d+s)/d)+(d-s)/4*Real.log ((d-s)/d) = d/2*phi (s/d) := by
  unfold phi
  rw [show (d+s)/d=1+s/d by field_simp,show (d-s)/d=1-s/d by field_simp]
  field_simp
  ring

theorem information_score (r : Correlations) : information r.b r.c r.t = score phi r.b r.c r.t := by
  obtain ⟨b,c,t,hc,hbc,hb,hl,hu,ht⟩ := r
  have hn : 0≤b*c := mul_nonneg (hc.trans hbc) hc
  change information b c t = score phi b c t
  unfold information score high low
  rw [← two_terms (1+t) (b+c) (by linarith),← two_terms (1-t) (b-c) (by linarith)]
  ring_nf

theorem independent_score {b c : ℝ} (hc : 0≤c) (order : c≤b) (hb : b<1) :
    score phi b c (b*c) = phi b+phi c-phi (b*c) := by
  have ap : 0<1+b := by linarith
  have an : 0<1-b := by linarith
  have cp : 0<1+c := by linarith
  have cn : 0<1-c := by linarith
  have tp : 0<1+b*c := by nlinarith [mul_nonneg (hc.trans order) hc]
  have tn : 0<1-b*c := by nlinarith [mul_nonneg an.le hc]
  unfold score phi high low
  rw [show 1+(b+c)/(1+b*c)=(1+b)*(1+c)/(1+b*c) by field_simp; ring,
      show 1-(b+c)/(1+b*c)=(1-b)*(1-c)/(1+b*c) by field_simp; ring,
      show 1+(b-c)/(1-b*c)=(1+b)*(1-c)/(1-b*c) by field_simp; ring,
      show 1-(b-c)/(1-b*c)=(1-b)*(1+c)/(1-b*c) by field_simp; ring]
  rw [Real.log_div (mul_pos ap cp).ne' tp.ne',Real.log_div (mul_pos an cn).ne' tp.ne',
    Real.log_div (mul_pos ap cn).ne' tn.ne',Real.log_div (mul_pos an cp).ne' tn.ne',
    Real.log_mul ap.ne' cp.ne',Real.log_mul an.ne' cn.ne',Real.log_mul ap.ne' cn.ne',Real.log_mul an.ne' cp.ne']
  field_simp [tp.ne',tn.ne']
  ring

theorem sharp_pair_bound (r : Correlations) :
    information r.b r.c r.t ≤ phi r.b + phi r.c - phi (r.b*r.c) := by
  rw [information_score, ← independent_score r.c_nonneg r.ordered r.b_lt]
  exact posterior_contraction r phi convex_phi

/-- Conditional independence of the two observations given the focal spin attains the bound. -/
theorem sharp_attained (r : Correlations) (h : r.t=r.b*r.c) :
    information r.b r.c r.t = phi r.b + phi r.c - phi (r.b*r.c) := by
  rw [information_score,h,independent_score r.c_nonneg r.ordered r.b_lt]

end IsingPair
