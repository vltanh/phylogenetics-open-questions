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
  g*(N - 2*xLeft*SL/3) + (1-g)*(SR - (1-xRight)*SE)/3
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

def seg (z : ℕ → ℝ) (i j : ℕ) := ∏ t ∈ Finset.Ico i j, z t

/-- The first pair is ascending. The remaining pair may be in either order. -/
def pairCF (z : ℕ → ℝ) (a b c d : ℕ) : ℝ :=
  let u := min c d
  let v := max c d
  if b < u then 1 - 2 * seg z b u / 3
  else if v < a then 1 - 2 * seg z v a / 3
  else seg z (max a u) (min b v) / 3

def others (N a b c d : ℕ) : Finset ℕ :=
  (Finset.range N).filter fun x => x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ d

def pairs (s : Finset ℕ) : Finset (ℕ × ℕ) := (s ×ˢ s).filter fun p => p.1 < p.2

def singles (z : ℕ → ℝ) (a b c d x : ℕ) : ℝ :=
  pairCF z a b c x + pairCF z a b d x

def aggregate (z : ℕ → ℝ) (s : Finset ℕ) (a b c d : ℕ) : ℝ :=
  pairCF z a b c d + (∑ x ∈ s, singles z a b c d x) +
    ∑ p ∈ pairs s, pairCF z a b p.1 p.2

def interior (z : ℕ → ℝ) (N a c : ℕ) : ℝ :=
  let b := a+1
  let d := c+1
  let s := others N a b c d
  aggregate z s a d b c + aggregate z s b c a d -
    aggregate z s a c b d - aggregate z s b d a c

def wrap (z : ℕ → ℝ) (b m : ℕ) : ℝ :=
  let c := b+1
  let s := others (m+1) 0 b c m
  aggregate z s 0 b c m + aggregate z s c m 0 b -
    aggregate z s 0 c b m - aggregate z s b m 0 c

def diff (F : ℕ → ℕ → ℝ) (i j : ℕ) : ℝ :=
  F i (j+1) + F (i+1) j - F i j - F (i+1) (j+1)

def Margins (F : ℕ → ℕ → ℝ) (N : ℕ) (δ : ℝ) : Prop :=
  (∀ i, i < N → F i N = F 0 i) ∧
  (∀ i j, i+1 < j → j < N → (0 < i ∨ j+1 < N) →
    0 ≤ diff F i j ∧ (i = 0 ∨ j+1 = N → δ ≤ diff F i j))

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

theorem interior_one (z : ℕ → ℝ) (a c x : ℕ) (h : a+1 < c)
    (hx : x ≠ a ∧ x ≠ a+1 ∧ x ≠ c ∧ x ≠ c+1) :
    singles z a (c+1) (a+1) c x + singles z (a+1) c a (c+1) x -
    singles z a c (a+1) (c+1) x - singles z (a+1) (c+1) a c x = 0 := by
  sorry

theorem interior_two (z : ℕ → ℝ) (a c x y : ℕ) (h : a+1 < c) (hxy : x < y)
    (hx : x ≠ a ∧ x ≠ a+1 ∧ x ≠ c ∧ x ≠ c+1)
    (hy : y ≠ a ∧ y ≠ a+1 ∧ y ≠ c ∧ y ≠ c+1) :
    pairCF z a (c+1) x y + pairCF z (a+1) c x y -
    pairCF z a c x y - pairCF z (a+1) (c+1) x y =
    if x < a ∧ c+1 < y then seg z (a+1) c * (1-z a)*(1-z c)/3 else 0 := by
  sorry

theorem interior_sum (z : ℕ → ℝ) (N a c : ℕ) (h : a+1 < c) (hc : c+1 < N) :
    interior z N a c = (a : ℝ) * (N-c-2 : ℝ) * seg z (a+1) c * (1-z a)*(1-z c)/3 := by
  sorry

theorem wrap_one (z : ℕ → ℝ) (b m x : ℕ) (hb : 0 < b) (hc : b+1 < m)
    (hx : 0 < x ∧ x < m ∧ x ≠ b ∧ x ≠ b+1) :
    singles z 0 b (b+1) m x + singles z (b+1) m 0 b x -
    singles z 0 (b+1) b m x - singles z b m 0 (b+1) x =
    (1-z b)*(1 + if x < b then seg z x b else seg z (b+1) x) := by
  sorry

theorem wrap_two (z : ℕ → ℝ) (b m x y : ℕ)
    (hxy : x < y) (hx : 0 < x ∧ x < m ∧ x ≠ b ∧ x ≠ b+1)
    (hy : 0 < y ∧ y < m ∧ y ≠ b ∧ y ≠ b+1) :
    pairCF z 0 b x y + pairCF z (b+1) m x y -
    pairCF z 0 (b+1) x y - pairCF z b m x y =
    (1-z b)/3 * (if y < b then 2*seg z y b else if b+1 < x then
      2*seg z (b+1) x else seg z x b + seg z (b+1) y) := by
  sorry

theorem wrap_lower (z : ℕ → ℝ) (b m : ℕ) (hb : 0 < b) (hc : b+1 < m)
    (hz : ∀ i, 0 ≤ z i) (hle : z b ≤ 1) :
    2*(1-z b) ≤ wrap z b m := by
  sorry

theorem rectangle (F : ℕ → ℕ → ℝ) (a b c d : ℕ) (hab : a ≤ b) (hcd : c ≤ d) :
    (∑ i ∈ Finset.Ico a b, ∑ j ∈ Finset.Ico c d, diff F i j) =
    F a d + F b c - F a c - F b d := by
  sorry

theorem rectangle_margin (F : ℕ → ℕ → ℝ) (N : ℕ) (δ : ℝ) (h : Margins F N δ)
    (a b c d : ℕ) (hab : a ≤ b) (hbc : b < c) (hcd : c < d) (hd : d ≤ N)
    (hr : 0 < a ∨ d < N) :
    0 ≤ F a d + F b c - F a c - F b d ∧
    (a < b → a = 0 ∨ d = N → δ ≤ F a d + F b c - F a c - F b d) := by
  sorry

theorem crossing_bounds (F : ℕ → ℕ → ℝ) (N : ℕ) (δ : ℝ) (h : Margins F N δ)
    (a b c d : ℕ) (hab : a < b) (hbc : b < c) (hcd : c < d) (hd : d < N) :
    F a c + F b d + (if a = 0 then δ else 0) ≤
      min (F a b + F c d) (F a d + F b c) := by
  sorry

theorem chord_witness (F : ℕ → ℕ → ℝ) (N : ℕ) (δ : ℝ) (h : Margins F N δ)
    (i j : ℕ) (hi : i+1 < j) (hj : j < N) (hwrap : 0 < i ∨ j+1 < N) :
    ∃ b c d, 0 < b ∧ b < c ∧ c < d ∧ d < N ∧
      ((i = 0 ∧ j = c) ∨ (i = b ∧ j = d)) ∧
      F 0 c + F b d + δ ≤ min (F 0 b + F c d) (F 0 d + F b c) := by
  sorry

theorem noise_separation (a b c x y z ε δ : ℝ)
    (low : a ≤ 0) (high : δ ≤ b) (err : 8*ε < δ)
    (ha : |x-a| ≤ 4*ε) (hb : |y-b| ≤ 4*ε)
    (hc : |z-c| ≤ 4*ε) (hc' : δ ≤ c) :
    x < min y z := by
  sorry

theorem parent_sum {ι : Type} (s : Finset ι) (t u v : ι → ℝ)
    (g x y : ℝ) :
    (∑ i ∈ s, (g*(1-2*x*t i/3) + (1-g)*(u i-(1-y)*v i)/3)) =
    g*((s.card : ℝ)-2*x*(∑ i ∈ s, t i)/3) +
      (1-g)*((∑ i ∈ s, u i)-(1-y)*(∑ i ∈ s, v i))/3 := by
  sorry

theorem middle_sum_seven (x y z a b : ℝ) (hx : 0 < x) (hx1 : x < 1)
    (hy : 0 < y) (hy1 : y < 1) (hz : 0 < z) (hz1 : z < 1)
    (ha : 0 < a) (hb : 0 < b) :
    let L3 := 2*a*x*(1-y)/3
    let L4 := a*x*y*(1-z)/3
    let R2 := b*y*z*(1-x)/3
    let R3 := 2*b*z*(1-y)/3
    let M := 2*y*(1-x)*(1-z)/3
    3*M/(2*(2*L4/L3)*(2*R2/R3)) = sevenScalar y := by
  sorry

theorem middle_sum_large (x y z a b c : ℝ)
    (hx : 0 < x) (hy : 0 < y) (hy1 : y < 1) (hz : 0 < z) (hz1 : z < 1)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    let L3 := (c+1)*a*x*(1-y)/3
    let L4 := c*a*x*y*(1-z)/3
    let R3 := 2*b*z*(1-y)/3
    let R4 := 3*b*(1-z)/3
    (c+1)/c*(L4/L3) = crossLeft y z ∧ 3/2*(R3/R4) = crossRight y z := by
  sorry

theorem four_family (a b g : ℝ) (ha : 0 < a) (hb : 0 < b) (hl : a < g) (hr : g < 1-b) :
    0 < g ∧ g < 1 ∧ 0 < recoverLeft a g ∧ recoverLeft a g < 1 ∧
      0 < recoverRight b g ∧ recoverRight b g < 1 ∧
      g*(1-recoverLeft a g) = a ∧ (1-g)*(1-recoverRight b g) = b := by
  sorry

end GeneralCycleChallenge
