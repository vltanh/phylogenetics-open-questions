import GeneralCycle.Main

open scoped BigOperators
namespace GeneralCycleChallenge
open GeneralCycle

theorem middle_pair_inverse (u v : ℝ) (hu : 0 < u) (hu1 : u < 1)
    (hv : 0 < v) (hv1 : v < 1) :
    middleThird (crossLeft u v) (crossRight u v) = u ∧
    middleFourth (crossLeft u v) (crossRight u v) = v := by
  exact GeneralCycle.middle_pair_inverse u v hu hu1 hv hv1

theorem middle_pair_unique (u v a b : ℝ)
    (hu : 0 < u) (hu1 : u < 1) (hv : 0 < v) (hv1 : v < 1)
    (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b) (hb1 : b < 1)
    (hp : crossLeft u v = crossLeft a b)
    (hq : crossRight u v = crossRight a b) :
    u=a ∧ v=b := by
  exact GeneralCycle.middle_pair_unique u v a b hu hu1 hv hv1 ha ha1 hb hb1 hp hq

theorem seven_scalar_positive (u : ℝ) (hu : 0 < u) (hu1 : u < 1) :
    0 < sevenScalar u := by
  exact GeneralCycle.seven_scalar_positive u hu hu1

theorem seven_scalar_quadratic (u : ℝ) (hu : u ≠ 0) :
    sevenPolynomial (sevenScalar u) u = 0 := by
  exact GeneralCycle.seven_scalar_quadratic u hu

theorem seven_scalar_unique (u v : ℝ) (hu : 0 < u) (hu1 : u < 1)
    (hv : 0 < v) (hv1 : v < 1)
    (h : sevenScalar u = sevenScalar v) : u=v := by
  exact GeneralCycle.seven_scalar_unique u v hu hu1 hv hv1 h

theorem mixture_contrast (g i j d P xi xj : ℝ) :
    generalDelta g i j d P xi xj =
      g * (i*(d-j-2)*P*(1-xi)*(1-xj)/3) +
      (1-g) * ((i-1)*(d-j-1)*P*(1-xi)*(1-xj)/3) := by
  exact GeneralCycle.mixture_contrast g i j d P xi xj

theorem one_gap_nonnegative (t u : ℝ) (ht : t ≤ 1) (hu : u ≤ 1) :
    0 ≤ gap t u := by
  exact GeneralCycle.one_gap_nonnegative t u ht hu

theorem one_gap_positive (t u : ℝ) (ht : t < 1) (hu : u ≤ 1) :
    0 < gap t u := by
  exact GeneralCycle.one_gap_positive t u ht hu

theorem coefficient_sum_positive {α : Type*} (s : Finset α) (t u : α → ℝ)
    (ht : ∀ i ∈ s, t i ≤ 1) (hu : ∀ i ∈ s, u i ≤ 1)
    (hstrict : ∃ i ∈ s, t i < 1) :
    0 < ∑ i ∈ s, gap (t i) (u i) := by
  exact GeneralCycle.coefficient_sum_positive s t u ht hu hstrict

theorem inheritance_recovery (g xLeft xRight N SL SR SE : ℝ)
    (hc : coefficient N SL SR ≠ 0) :
    recoverG (f01 g xLeft xRight N SL SR SE) N SL SR SE
      (g*(1-xLeft)) ((1-g)*(1-xRight)) = g := by
  exact GeneralCycle.inheritance_recovery g xLeft xRight N SL SR SE hc

theorem endpoint_recovery (g xLeft xRight : ℝ) (hg : 0 < g) (hg1 : g < 1) :
    recoverLeft (g*(1-xLeft)) g = xLeft ∧
    recoverRight ((1-g)*(1-xRight)) g = xRight := by
  exact GeneralCycle.endpoint_recovery g xLeft xRight hg hg1

theorem endpoint_uniqueness (g g' xLeft xLeft' xRight xRight' N SL SR SE : ℝ)
    (hg : 0 < g) (hg1 : g < 1) (hg' : 0 < g') (hg1' : g' < 1)
    (hc : 0 < coefficient N SL SR)
    (ha : g*(1-xLeft) = g'*(1-xLeft'))
    (hb : (1-g)*(1-xRight) = (1-g')*(1-xRight'))
    (hF : f01 g xLeft xRight N SL SR SE =
      f01 g' xLeft' xRight' N SL SR SE) :
    g=g' ∧ xLeft=xLeft' ∧ xRight=xRight' := by
  exact GeneralCycle.endpoint_uniqueness g g' xLeft xLeft' xRight xRight' N SL SR SE hg hg1 hg' hg1' hc ha hb hF

theorem weighted_recurrence (x y ratio pref : ℝ) (hx : x ≠ 0)
    (h : ratio = (1-y)*x/(pref*(1-x))) (hpref : pref ≠ 0)
    (hx1 : x ≠ 1) :
    weightedStep ratio pref x = y := by
  exact GeneralCycle.weighted_recurrence x y ratio pref hx h hpref hx1

theorem linear_cf_identity (g xLeft xRight N SL SR SE : ℝ) :
    f01 g xLeft xRight N SL SR SE =
      SR/3 + g*coefficient N SL SR +
      2*g*(1-xLeft)*SL/3 - (1-g)*(1-xRight)*SE/3 := by
  exact GeneralCycle.linear_cf_identity g xLeft xRight N SL SR SE

end GeneralCycleChallenge
