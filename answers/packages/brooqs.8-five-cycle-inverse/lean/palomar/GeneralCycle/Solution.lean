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

theorem interior_one (z : ℕ → ℝ) (a c x : ℕ) (h : a+1 < c)
    (hx : x ≠ a ∧ x ≠ a+1 ∧ x ≠ c ∧ x ≠ c+1) :
    singles z a (c+1) (a+1) c x + singles z (a+1) c a (c+1) x -
    singles z a c (a+1) (c+1) x - singles z (a+1) (c+1) a c x = 0 := by
  exact GeneralCycle.interior_one z a c x h hx

theorem interior_two (z : ℕ → ℝ) (a c x y : ℕ) (h : a+1 < c) (hxy : x < y)
    (hx : x ≠ a ∧ x ≠ a+1 ∧ x ≠ c ∧ x ≠ c+1)
    (hy : y ≠ a ∧ y ≠ a+1 ∧ y ≠ c ∧ y ≠ c+1) :
    pairCF z a (c+1) x y + pairCF z (a+1) c x y -
    pairCF z a c x y - pairCF z (a+1) (c+1) x y =
    if x < a ∧ c+1 < y then seg z (a+1) c * (1-z a)*(1-z c)/3 else 0 := by
  exact GeneralCycle.interior_two z a c x y h hxy hx hy

theorem interior_sum (z : ℕ → ℝ) (N a c : ℕ) (h : a+1 < c) (hc : c+1 < N) :
    interior z N a c = (a : ℝ) * (N-c-2 : ℝ) * seg z (a+1) c * (1-z a)*(1-z c)/3 := by
  exact GeneralCycle.interior_sum z N a c h hc

theorem wrap_one (z : ℕ → ℝ) (b m x : ℕ) (hb : 0 < b) (hc : b+1 < m)
    (hx : 0 < x ∧ x < m ∧ x ≠ b ∧ x ≠ b+1) :
    singles z 0 b (b+1) m x + singles z (b+1) m 0 b x -
    singles z 0 (b+1) b m x - singles z b m 0 (b+1) x =
    (1-z b)*(1 + if x < b then seg z x b else seg z (b+1) x) := by
  exact GeneralCycle.wrap_one z b m x hb hc hx

theorem wrap_two (z : ℕ → ℝ) (b m x y : ℕ)
    (hxy : x < y) (hx : 0 < x ∧ x < m ∧ x ≠ b ∧ x ≠ b+1)
    (hy : 0 < y ∧ y < m ∧ y ≠ b ∧ y ≠ b+1) :
    pairCF z 0 b x y + pairCF z (b+1) m x y -
    pairCF z 0 (b+1) x y - pairCF z b m x y =
    (1-z b)/3 * (if y < b then 2*seg z y b else if b+1 < x then
      2*seg z (b+1) x else seg z x b + seg z (b+1) y) := by
  exact GeneralCycle.wrap_two z b m x y hxy hx hy

theorem wrap_lower (z : ℕ → ℝ) (b m : ℕ) (hb : 0 < b) (hc : b+1 < m)
    (hz : ∀ i, 0 ≤ z i) (hle : z b ≤ 1) :
    2*(1-z b) ≤ wrap z b m := by
  exact GeneralCycle.wrap_lower z b m hb hc hz hle

theorem rectangle (F : ℕ → ℕ → ℝ) (a b c d : ℕ) (hab : a ≤ b) (hcd : c ≤ d) :
    (∑ i ∈ Finset.Ico a b, ∑ j ∈ Finset.Ico c d, diff F i j) =
    F a d + F b c - F a c - F b d := by
  exact GeneralCycle.rectangle F a b c d hab hcd

theorem rectangle_margin (F : ℕ → ℕ → ℝ) (N : ℕ) (δ : ℝ) (h : Margins F N δ)
    (a b c d : ℕ) (hab : a ≤ b) (hbc : b < c) (hcd : c < d) (hd : d ≤ N)
    (hr : 0 < a ∨ d < N) :
    0 ≤ F a d + F b c - F a c - F b d ∧
    (a < b → a = 0 ∨ d = N → δ ≤ F a d + F b c - F a c - F b d) := by
  exact GeneralCycle.rectangle_margin F N δ h a b c d hab hbc hcd hd hr

theorem crossing_bounds (F : ℕ → ℕ → ℝ) (N : ℕ) (δ : ℝ) (h : Margins F N δ)
    (a b c d : ℕ) (hab : a < b) (hbc : b < c) (hcd : c < d) (hd : d < N) :
    F a c + F b d + (if a = 0 then δ else 0) ≤
      min (F a b + F c d) (F a d + F b c) := by
  exact GeneralCycle.crossing_bounds F N δ h a b c d hab hbc hcd hd

theorem chord_witness (F : ℕ → ℕ → ℝ) (N : ℕ) (δ : ℝ) (h : Margins F N δ)
    (i j : ℕ) (hi : i+1 < j) (hj : j < N) (hwrap : 0 < i ∨ j+1 < N) :
    ∃ b c d, 0 < b ∧ b < c ∧ c < d ∧ d < N ∧
      ((i = 0 ∧ j = c) ∨ (i = b ∧ j = d)) ∧
      F 0 c + F b d + δ ≤ min (F 0 b + F c d) (F 0 d + F b c) := by
  exact GeneralCycle.chord_witness F N δ h i j hi hj hwrap

theorem noise_separation (a b c x y z ε δ : ℝ)
    (low : a ≤ 0) (high : δ ≤ b) (err : 8*ε < δ)
    (ha : |x-a| ≤ 4*ε) (hb : |y-b| ≤ 4*ε)
    (hc : |z-c| ≤ 4*ε) (hc' : δ ≤ c) :
    x < min y z := by
  exact GeneralCycle.noise_separation a b c x y z ε δ low high err ha hb hc hc'

theorem parent_sum {ι : Type} (s : Finset ι) (t u v : ι → ℝ)
    (g x y : ℝ) :
    (∑ i ∈ s, (g*(1-2*x*t i/3) + (1-g)*(u i-(1-y)*v i)/3)) =
    g*((s.card : ℝ)-2*x*(∑ i ∈ s, t i)/3) +
      (1-g)*((∑ i ∈ s, u i)-(1-y)*(∑ i ∈ s, v i))/3 := by
  exact GeneralCycle.parent_sum s t u v g x y

theorem middle_sum_seven (x y z a b : ℝ) (hx : 0 < x) (hx1 : x < 1)
    (hy : 0 < y) (hy1 : y < 1) (hz : 0 < z) (hz1 : z < 1)
    (ha : 0 < a) (hb : 0 < b) :
    let L3 := 2*a*x*(1-y)/3
    let L4 := a*x*y*(1-z)/3
    let R2 := b*y*z*(1-x)/3
    let R3 := 2*b*z*(1-y)/3
    let M := 2*y*(1-x)*(1-z)/3
    3*M/(2*(2*L4/L3)*(2*R2/R3)) = sevenScalar y := by
  exact GeneralCycle.middle_sum_seven x y z a b hx hx1 hy hy1 hz hz1 ha hb

theorem middle_sum_large (x y z a b c : ℝ)
    (hx : 0 < x) (hy : 0 < y) (hy1 : y < 1) (hz : 0 < z) (hz1 : z < 1)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    let L3 := (c+1)*a*x*(1-y)/3
    let L4 := c*a*x*y*(1-z)/3
    let R3 := 2*b*z*(1-y)/3
    let R4 := 3*b*(1-z)/3
    (c+1)/c*(L4/L3) = crossLeft y z ∧ 3/2*(R3/R4) = crossRight y z := by
  exact GeneralCycle.middle_sum_large x y z a b c hx hy hy1 hz hz1 ha hb hc

theorem four_family (a b g : ℝ) (ha : 0 < a) (hb : 0 < b) (hl : a < g) (hr : g < 1-b) :
    0 < g ∧ g < 1 ∧ 0 < recoverLeft a g ∧ recoverLeft a g < 1 ∧
      0 < recoverRight b g ∧ recoverRight b g < 1 ∧
      g*(1-recoverLeft a g) = a ∧ (1-g)*(1-recoverRight b g) = b := by
  exact GeneralCycle.four_family a b g ha hb hl hr

end GeneralCycleChallenge
