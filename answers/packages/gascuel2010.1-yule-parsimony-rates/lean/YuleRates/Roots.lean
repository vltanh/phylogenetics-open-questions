module
public import YuleRates.Parameters
@[expose] public noncomputable section
namespace YuleRates

def qSlow (r : ℝ) := slow r / base r
def qFast (r : ℝ) := (damping r-slow r)/base r

lemma slow_parameters (r : ℝ) (hr : 0 < r) (hc : r < 1/6) :
    0 < slow r ∧ slow r < base r ∧
      (slow r)^2-damping r*slow r+(base r)^2=0 ∧
      0 < qSlow r ∧ qSlow r < 1 ∧ 1 < qFast r ∧ 0 < base r*(qFast r-1) := by
  have hp := base_parameters r hr hc
  have ha : 0 < damping r := by linarith [hp.2.2.2]
  have hd : 0 < (damping r)^2-4*(base r)^2 := by
    nlinarith [mul_pos (show 0 < damping r-2*base r by linarith [hp.2.2.2])
      (show 0 < damping r+2*base r by linarith)]
  have hdpos : 0 < Real.sqrt ((damping r)^2-4*(base r)^2) := Real.sqrt_pos.2 hd
  have hdsq := Real.sq_sqrt hd.le
  have hda : Real.sqrt ((damping r)^2-4*(base r)^2) < damping r := by
    by_contra! hn
    have hh := mul_nonneg (sub_nonneg.mpr hn) (add_nonneg hdpos.le ha.le)
    nlinarith [sq_pos_of_pos hp.1]
  have hdb : damping r-2*base r < Real.sqrt ((damping r)^2-4*(base r)^2) := by
    by_contra! hn
    have hh := mul_nonneg (sub_nonneg.mpr hn)
      (show 0 ≤ damping r-2*base r+Real.sqrt ((damping r)^2-4*(base r)^2) by linarith [hp.2.2.2])
    nlinarith [mul_pos hp.1 (show 0 < damping r-2*base r by linarith [hp.2.2.2])]
  have hs : 0 < slow r := by unfold slow; linarith
  have hsb : slow r < base r := by unfold slow; linarith
  have he : (slow r)^2-damping r*slow r+(base r)^2=0 := by
    unfold slow
    nlinarith
  have hql : 0 < qSlow r := div_pos hs hp.1
  have hq1 : qSlow r < 1 := (div_lt_one hp.1).2 hsb
  have hqf : 1 < qFast r := (one_lt_div hp.1).2 (by linarith [hp.2.2.2])
  exact ⟨hs,hsb,he,hql,hq1,hqf,mul_pos hp.1 (sub_pos.mpr hqf)⟩

lemma ratio_factor (r : ℝ) (hr : 0 < r) (hc : r < 1/6) (q : ℝ) :
    base r-damping r*q+base r*q^2 = -base r*(qFast r-q)*(q-qSlow r) := by
  have hp := base_parameters r hr hc
  have hs := (slow_parameters r hr hc).2.2.1
  unfold qFast qSlow
  field_simp [hp.1.ne']
  nlinarith

lemma ratio_algebra (a b y z : ℝ) (hy : y ≠ 0) :
    ((b*y-a*z+y^2/2-3*z^2/2)*y-z*(-z*(b+y)))/y^2 =
      b-a*(z/y)+b*(z/y)^2+y/2*(1-(z/y)^2) := by
  field_simp
  ring

end YuleRates
