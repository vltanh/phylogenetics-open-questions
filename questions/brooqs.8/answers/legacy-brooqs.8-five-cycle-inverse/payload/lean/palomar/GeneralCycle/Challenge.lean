import Mathlib

-- BEGIN GENERAL-CYCLE DEFINITIONS
noncomputable section
namespace GeneralCycle

def crossLeft (u v : ℝ) : ℝ := u * (1-v) / (1-u)
def crossRight (u v : ℝ) : ℝ := v * (1-u) / (1-v)
def middleThird (p q : ℝ) : ℝ := p * (1+q) / (1+p)
def middleFourth (p q : ℝ) : ℝ := q * (1+p) / (1+q)
def sevenScalar (u : ℝ) : ℝ := (1-u)^2/u
def sevenPolynomial (K u : ℝ) : ℝ := u^2-(2+K)*u+1
def gap (t u : ℝ) : ℝ := 1-(2*t+u)/3
def coefficient (N SL SR : ℝ) : ℝ := N-(2*SL+SR)/3
def f01 (g xLeft xRight N SL SR SE : ℝ) : ℝ :=
  SR/3 + g*coefficient N SL SR +
    2*g*(1-xLeft)*SL/3 - (1-g)*(1-xRight)*SE/3
def recoverG (F N SL SR SE a b : ℝ) : ℝ :=
  (F-SR/3-2*a*SL/3+b*SE/3)/coefficient N SL SR
def recoverLeft (a g : ℝ) : ℝ := 1-a/g
def recoverRight (b g : ℝ) : ℝ := 1-b/(1-g)
def mixWeight (g i j d : ℝ) : ℝ :=
  g*i*(d-j-2)+(1-g)*(i-1)*(d-j-1)
def generalDelta (g i j d P xi xj : ℝ) : ℝ :=
  mixWeight g i j d * P * (1-xi)*(1-xj)/3
def weightedStep (ratio pref x : ℝ) : ℝ :=
  1-pref*ratio*(1-x)/x

end GeneralCycle
-- END GENERAL-CYCLE DEFINITIONS

open scoped BigOperators
namespace GeneralCycleChallenge
open GeneralCycle

theorem middle_pair_inverse (u v : ℝ) (hu : 0 < u) (hu1 : u < 1)
    (hv : 0 < v) (hv1 : v < 1) :
    middleThird (crossLeft u v) (crossRight u v) = u ∧
    middleFourth (crossLeft u v) (crossRight u v) = v := by
  sorry

theorem middle_pair_unique (u v a b : ℝ)
    (hu : 0 < u) (hu1 : u < 1) (hv : 0 < v) (hv1 : v < 1)
    (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b) (hb1 : b < 1)
    (hp : crossLeft u v = crossLeft a b)
    (hq : crossRight u v = crossRight a b) :
    u=a ∧ v=b := by
  sorry

theorem seven_scalar_positive (u : ℝ) (hu : 0 < u) (hu1 : u < 1) :
    0 < sevenScalar u := by
  sorry

theorem seven_scalar_quadratic (u : ℝ) (hu : u ≠ 0) :
    sevenPolynomial (sevenScalar u) u = 0 := by
  sorry

theorem seven_scalar_unique (u v : ℝ) (hu : 0 < u) (hu1 : u < 1)
    (hv : 0 < v) (hv1 : v < 1)
    (h : sevenScalar u = sevenScalar v) : u=v := by
  sorry

theorem mixture_contrast (g i j d P xi xj : ℝ) :
    generalDelta g i j d P xi xj =
      g * (i*(d-j-2)*P*(1-xi)*(1-xj)/3) +
      (1-g) * ((i-1)*(d-j-1)*P*(1-xi)*(1-xj)/3) := by
  sorry

theorem one_gap_nonnegative (t u : ℝ) (ht : t ≤ 1) (hu : u ≤ 1) :
    0 ≤ gap t u := by
  sorry

theorem one_gap_positive (t u : ℝ) (ht : t < 1) (hu : u ≤ 1) :
    0 < gap t u := by
  sorry

theorem coefficient_sum_positive {α : Type*} (s : Finset α) (t u : α → ℝ)
    (ht : ∀ i ∈ s, t i ≤ 1) (hu : ∀ i ∈ s, u i ≤ 1)
    (hstrict : ∃ i ∈ s, t i < 1) :
    0 < ∑ i ∈ s, gap (t i) (u i) := by
  sorry

theorem inheritance_recovery (g xLeft xRight N SL SR SE : ℝ)
    (hc : coefficient N SL SR ≠ 0) :
    recoverG (f01 g xLeft xRight N SL SR SE) N SL SR SE
      (g*(1-xLeft)) ((1-g)*(1-xRight)) = g := by
  sorry

theorem endpoint_recovery (g xLeft xRight : ℝ) (hg : 0 < g) (hg1 : g < 1) :
    recoverLeft (g*(1-xLeft)) g = xLeft ∧
    recoverRight ((1-g)*(1-xRight)) g = xRight := by
  sorry

theorem endpoint_uniqueness (g g' xLeft xLeft' xRight xRight' N SL SR SE : ℝ)
    (hg : 0 < g) (hg1 : g < 1) (hg' : 0 < g') (hg1' : g' < 1)
    (hc : 0 < coefficient N SL SR)
    (ha : g*(1-xLeft) = g'*(1-xLeft'))
    (hb : (1-g)*(1-xRight) = (1-g')*(1-xRight'))
    (hF : f01 g xLeft xRight N SL SR SE =
      f01 g' xLeft' xRight' N SL SR SE) :
    g=g' ∧ xLeft=xLeft' ∧ xRight=xRight' := by
  sorry

theorem weighted_recurrence (x y ratio pref : ℝ) (hx : x ≠ 0)
    (h : ratio = (1-y)*x/(pref*(1-x))) (hpref : pref ≠ 0)
    (hx1 : x ≠ 1) :
    weightedStep ratio pref x = y := by
  sorry

theorem linear_cf_identity (g xLeft xRight N SL SR SE : ℝ) :
    f01 g xLeft xRight N SL SR SE =
      SR/3 + g*coefficient N SL SR +
      2*g*(1-xLeft)*SL/3 - (1-g)*(1-xRight)*SE/3 := by
  sorry

end GeneralCycleChallenge
