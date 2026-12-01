import GeneralCycle.Defs

open scoped BigOperators
namespace GeneralCycle

theorem middle_pair_inverse (u v : ℝ) (hu : 0 < u) (hu1 : u < 1)
    (hv : 0 < v) (hv1 : v < 1) :
    middleThird (crossLeft u v) (crossRight u v) = u ∧
    middleFourth (crossLeft u v) (crossRight u v) = v := by
  have ha : 1-u ≠ 0 := by linarith
  have hb : 1-v ≠ 0 := by linarith
  have hp : 0 < crossLeft u v := by unfold crossLeft; positivity
  have hq : 0 < crossRight u v := by unfold crossRight; positivity
  have h1 : 1+crossLeft u v ≠ 0 := by positivity
  have h2 : 1+crossRight u v ≠ 0 := by positivity
  constructor <;> unfold middleThird middleFourth crossLeft crossRight <;>
    field_simp [ha,hb,h1,h2] <;> ring

theorem middle_pair_unique (u v a b : ℝ)
    (hu : 0 < u) (hu1 : u < 1) (hv : 0 < v) (hv1 : v < 1)
    (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b) (hb1 : b < 1)
    (hp : crossLeft u v = crossLeft a b)
    (hq : crossRight u v = crossRight a b) :
    u=a ∧ v=b := by
  have h1 := middle_pair_inverse u v hu hu1 hv hv1
  have h2 := middle_pair_inverse a b ha ha1 hb hb1
  rw [hp,hq] at h1
  exact ⟨h1.1.symm.trans h2.1,h1.2.symm.trans h2.2⟩

theorem seven_scalar_positive (u : ℝ) (hu : 0 < u) (hu1 : u < 1) :
    0 < sevenScalar u := by
  unfold sevenScalar
  have hnum : 0 < (1-u)^2 := sq_pos_of_pos (by linarith)
  exact div_pos hnum hu

theorem seven_scalar_quadratic (u : ℝ) (hu : u ≠ 0) :
    sevenPolynomial (sevenScalar u) u = 0 := by
  unfold sevenPolynomial sevenScalar
  field_simp [hu]
  ring

theorem seven_scalar_unique (u v : ℝ) (hu : 0 < u) (hu1 : u < 1)
    (hv : 0 < v) (hv1 : v < 1)
    (h : sevenScalar u = sevenScalar v) : u=v := by
  have hprod : u*v < 1 := calc
    u*v < 1*v := mul_lt_mul_of_pos_right hu1 hv
    _ = v := one_mul _
    _ < 1 := hv1
  have hn : 1-u*v ≠ 0 := ne_of_gt (by linarith)
  have hEq : v*(1-u)^2 = u*(1-v)^2 := by
    unfold sevenScalar at h
    exact (div_eq_div_iff hu.ne' hv.ne').mp h
  have hf : (v-u)*(1-u*v) = 0 := by nlinarith [hEq]
  have hzero : v-u=0 := (mul_eq_zero.mp hf).resolve_right hn
  linarith

theorem mixture_contrast (g i j d P xi xj : ℝ) :
    generalDelta g i j d P xi xj =
      g * (i*(d-j-2)*P*(1-xi)*(1-xj)/3) +
      (1-g) * ((i-1)*(d-j-1)*P*(1-xi)*(1-xj)/3) := by
  unfold generalDelta mixWeight
  ring

theorem one_gap_nonnegative (t u : ℝ) (ht : t ≤ 1) (hu : u ≤ 1) :
    0 ≤ gap t u := by
  unfold gap
  linarith

theorem one_gap_positive (t u : ℝ) (ht : t < 1) (hu : u ≤ 1) :
    0 < gap t u := by
  unfold gap
  linarith

theorem coefficient_sum_positive {α : Type*} (s : Finset α) (t u : α → ℝ)
    (ht : ∀ i ∈ s, t i ≤ 1) (hu : ∀ i ∈ s, u i ≤ 1)
    (hstrict : ∃ i ∈ s, t i < 1) :
    0 < ∑ i ∈ s, gap (t i) (u i) := by
  have hn : ∀ i ∈ s, 0 ≤ gap (t i) (u i) := by
    intro i hi
    exact one_gap_nonnegative (t i) (u i) (ht i hi) (hu i hi)
  rcases hstrict with ⟨i,hi,hlt⟩
  exact Finset.sum_pos' hn ⟨i,hi,one_gap_positive (t i) (u i) hlt (hu i hi)⟩

theorem inheritance_recovery (g xLeft xRight N SL SR SE : ℝ)
    (hc : coefficient N SL SR ≠ 0) :
    recoverG (f01 g xLeft xRight N SL SR SE) N SL SR SE
      (g*(1-xLeft)) ((1-g)*(1-xRight)) = g := by
  unfold recoverG f01
  apply (div_eq_iff hc).2
  ring

theorem endpoint_recovery (g xLeft xRight : ℝ) (hg : 0 < g) (hg1 : g < 1) :
    recoverLeft (g*(1-xLeft)) g = xLeft ∧
    recoverRight ((1-g)*(1-xRight)) g = xRight := by
  have h1 : g ≠ 0 := ne_of_gt hg
  have h2 : 1-g ≠ 0 := ne_of_gt (by linarith)
  constructor
  · unfold recoverLeft
    field_simp [h1]
    ring
  · unfold recoverRight
    field_simp [h2]
    ring

theorem endpoint_uniqueness (g g' xLeft xLeft' xRight xRight' N SL SR SE : ℝ)
    (hg : 0 < g) (hg1 : g < 1) (hg' : 0 < g') (hg1' : g' < 1)
    (hc : 0 < coefficient N SL SR)
    (ha : g*(1-xLeft) = g'*(1-xLeft'))
    (hb : (1-g)*(1-xRight) = (1-g')*(1-xRight'))
    (hF : f01 g xLeft xRight N SL SR SE =
      f01 g' xLeft' xRight' N SL SR SE) :
    g=g' ∧ xLeft=xLeft' ∧ xRight=xRight' := by
  have hnon : coefficient N SL SR ≠ 0 := ne_of_gt hc
  have h1 := inheritance_recovery g xLeft xRight N SL SR SE hnon
  have h2 := inheritance_recovery g' xLeft' xRight' N SL SR SE hnon
  rw [hF,ha,hb] at h1
  have hgg : g=g' := h1.symm.trans h2
  subst g'
  have hleft : xLeft=xLeft' := by
    have hh := congrArg (fun z : ℝ => recoverLeft z g) ha
    rw [(endpoint_recovery g xLeft xRight hg hg1).1,
      (endpoint_recovery g xLeft' xRight' hg hg1).1] at hh
    exact hh
  have hright : xRight=xRight' := by
    have hh := congrArg (fun z : ℝ => recoverRight z g) hb
    rw [(endpoint_recovery g xLeft xRight hg hg1).2,
      (endpoint_recovery g xLeft' xRight' hg hg1).2] at hh
    exact hh
  exact ⟨rfl,hleft,hright⟩

theorem weighted_recurrence (x y ratio pref : ℝ) (hx : x ≠ 0)
    (h : ratio = (1-y)*x/(pref*(1-x))) (hpref : pref ≠ 0)
    (hx1 : x ≠ 1) :
    weightedStep ratio pref x = y := by
  unfold weightedStep
  rw [h]
  field_simp [hx,hpref,sub_ne_zero.mpr hx1.symm]
  ring

theorem linear_cf_identity (g xLeft xRight N SL SR SE : ℝ) :
    f01 g xLeft xRight N SL SR SE =
      SR/3 + g*coefficient N SL SR +
      2*g*(1-xLeft)*SL/3 - (1-g)*(1-xRight)*SE/3 := by
  rfl

end GeneralCycle
