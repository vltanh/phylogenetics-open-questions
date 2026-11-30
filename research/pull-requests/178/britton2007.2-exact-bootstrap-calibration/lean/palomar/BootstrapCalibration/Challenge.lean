import Mathlib

/-! Definitions shared literally with the independent Palomar challenge.
All probabilities refer to the equal-known-pendant CFN quartet experiment.
The internal fidelity is profiled over a specified compact interval. -/

namespace BootstrapCalibrationChallenge

noncomputable section

def kernel (x : ℝ) (a b : Bool) : ℝ :=
  if a = b then (1 + x) / 2 else (1 - x) / 2

/-- Pruning on the split 12|34, with stationary uniform root law. -/
def rawPattern (x y : ℝ) (a b c d : Bool) : ℝ :=
  (kernel x false a * kernel x false b *
      (kernel y false false * kernel x false c * kernel x false d +
       kernel y false true * kernel x true c * kernel x true d) +
   kernel x true a * kernel x true b *
      (kernel y true false * kernel x false c * kernel x false d +
       kernel y true true * kernel x true c * kernel x true d)) / 2

def pairPattern (x y : ℝ) (a b c d : Bool) : ℝ :=
  rawPattern x y a b c d + rawPattern x y (!a) (!b) (!c) (!d)

def constantBase (x : ℝ) : ℝ := (1 + 6 * x^2 + x^4) / 8
def splitBase (x : ℝ) : ℝ := (1 - x^2)^2 / 8
def singletonBase (x : ℝ) : ℝ := (1 - x^4) / 8
def shift (x y : ℝ) : ℝ := x^2 * (1 - y) / 2
def contrast (x y : ℝ) : ℝ := 1 + shift x y / splitBase x

/-- The part of the log likelihood depending on the internal edge. -/
def logObjective (a b : ℝ) (c k : ℝ) (z : ℝ) : ℝ :=
  c * Real.log (a - z) + k * Real.log (b + z)

def derivativeNumerator (a b c k z : ℝ) : ℝ :=
  a * k - b * c - (c + k) * z

def profilePoint (a b h c k : ℝ) : ℝ :=
  if a * k - b * c ≤ 0 then 0
  else if h * (c + k) ≤ a * k - b * c then h
  else (a * k - b * c) / (c + k)

/-- Profile after removing all factors common to the three topologies. -/
def profileLog (a b h c k : ℝ) : ℝ :=
  logObjective a b c k (profilePoint a b h c k) - k * Real.log b

/-- Informative-only likelihoods, with the common complement-pair factor included. -/
def likelihood0 (b r : ℝ) (i j k : ℕ) : ℝ := (b*r)^i * b^j * b^k
def likelihood1 (b r : ℝ) (i j k : ℕ) : ℝ := b^i * (b*r)^j * b^k
def likelihood2 (b r : ℝ) (i j k : ℕ) : ℝ := b^i * b^j * (b*r)^k

/-- Relative profiled likelihood of topology 0 on informative-only data. -/
def relativeProfile (r : ℝ) (i j k : ℕ) : ℝ :=
  r^i / (r^i + r^j + r^k)

/-- A uniformly broken maximum-count tie. -/
def vote0 (i j k : ℕ) : ℝ :=
  if j ≤ i ∧ k ≤ i then
    1 / (1 + (if j = i then 1 else 0) + (if k = i then 1 else 0))
  else 0

/-- Exact iid resampling, by conditioning on the next resampled split class.
This is a finite probability recursion, not a Monte Carlo estimate. -/
def bootstrapRec (p q s : ℝ) : ℕ → ℕ → ℕ → ℕ → ℝ
  | 0, i, j, k => vote0 i j k
  | n+1, i, j, k =>
      p * bootstrapRec p q s n (i+1) j k +
      q * bootstrapRec p q s n i (j+1) k +
      s * bootstrapRec p q s n i j (k+1)

def informativeBootstrap (i j k : ℕ) : ℝ :=
  bootstrapRec ((i:ℝ)/(i+j+k)) ((j:ℝ)/(i+j+k)) ((k:ℝ)/(i+j+k))
    (i+j+k) 0 0 0

def twoThirdsBootstrap (m : ℕ) : ℝ :=
  bootstrapRec (2/3) (1/3) 0 (3*m) 0 0 0

/-- The classical binomial iid-resampling law when only split classes 0 and 1 occur. -/
def binomialWeight (n j : ℕ) (p : ℝ) : ℝ :=
  (n.choose j : ℝ) * p^j * (1-p)^(n-j)

def binaryFailure (n : ℕ) (p : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n+1), binomialWeight n j p * (1-vote0 j (n-j) 0)


theorem quartet_classes (x y : ℝ) :
    pairPattern x y false false false false = constantBase x - shift x y ∧
    pairPattern x y false false true true = splitBase x + shift x y ∧
    pairPattern x y false true false true = splitBase x ∧
    pairPattern x y false true true false = splitBase x ∧
    pairPattern x y false false false true = singletonBase x ∧
    pairPattern x y false false true false = singletonBase x ∧
    pairPattern x y false true false false = singletonBase x ∧
    pairPattern x y true false false false = singletonBase x := by
  sorry

theorem class_normalization (x z : ℝ) :
    (constantBase x-z) + (splitBase x+z) + 2*splitBase x +
      4*singletonBase x = 1 := by
  sorry

theorem rawPattern_pos {x y : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hy0 : 0 < y) (hy1 : y < 1) (a b c d : Bool) :
    0 < rawPattern x y a b c d := by
  sorry

theorem contrast_gt_one {x y : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hy0 : 0 < y) (hy1 : y < 1) : 1 < contrast x y := by
  sorry

theorem finite_parameter_witness :
    splitBase (9/10) = 361/80000 ∧
    shift (9/10) (1/2) = 81/400 ∧
    contrast (9/10) (1/2) = 16561/361 ∧
    (27:ℝ) < 16561/361 := by
  sorry

theorem small_contrast_realization (u : ℝ) :
    contrast (1/2) (1 - 9*u/16) = 1 + u := by
  sorry

theorem likelihood_factorization (b r : ℝ) (i j k : ℕ) :
    likelihood0 b r i j k = b^(i+j+k) * r^i ∧
    likelihood1 b r i j k = b^(i+j+k) * r^j ∧
    likelihood2 b r i j k = b^(i+j+k) * r^k := by
  sorry

theorem profile_informative {b r R : ℝ} (hb : 0 ≤ b)
    (hr : 0 ≤ r) (hrR : r ≤ R) (i j k : ℕ) :
    likelihood0 b r i j k ≤ likelihood0 b R i j k := by
  sorry

theorem normalized_likelihood {b r : ℝ} (hb : 0 < b) (hr : 0 < r)
    (i j k : ℕ) :
    likelihood0 b r i j k /
      (likelihood0 b r i j k + likelihood1 b r i j k + likelihood2 b r i j k) =
      relativeProfile r i j k := by
  sorry

theorem profile_solver {a b h c k : ℝ}
    (hh : 0 ≤ h) (ha : h < a) (hb : 0 < b) (hc : 0 ≤ c) (hk : 0 ≤ k) :
    profilePoint a b h c k ∈ Set.Icc (0:ℝ) h ∧
    ∀ z ∈ Set.Icc (0:ℝ) h,
      logObjective a b c k z ≤ logObjective a b c k (profilePoint a b h c k) := by
  sorry

theorem inactive_profile {a b h c k : ℝ} (hD : a*k-b*c ≤ 0) :
    profileLog a b h c k = c*Real.log a := by
  sorry

theorem active_profile {a b h c k : ℝ}
    (hh : 0 < h) (ha : h < a) (hb : 0 < b) (hc : 0 ≤ c) (hk : 0 ≤ k)
    (hD : 0 < a*k-b*c) : c*Real.log a < profileLog a b h c k := by
  sorry

theorem active_profile_order {a b h c k l : ℝ}
    (hh : 0 < h) (ha : h < a) (hb : 0 < b) (hc : 0 ≤ c)
    (hl : 0 ≤ l) (hlk : l < k) (hD : 0 < a*k-b*c) :
    profileLog a b h c l < profileLog a b h c k := by
  sorry

theorem unanimous_bootstrap {n : ℕ} (hn : 0 < n) :
    informativeBootstrap n 0 0 = 1 := by
  sorry

theorem selected_profile_bounds {r : ℝ} (hr : 1 ≤ r) (i j k : ℕ)
    (hj : j ≤ i) (hk : k ≤ i) :
    (1/3:ℝ) ≤ relativeProfile r i j k ∧ relativeProfile r i j k ≤ 1 := by
  sorry

theorem one_sided_gap_upper {r p q s : ℝ} (hr : 1 ≤ r)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : 0 ≤ s) (hsum : p+q+s=1)
    (n i j k : ℕ) (hj : j ≤ i) (hk : k ≤ i) :
    bootstrapRec p q s n 0 0 0 - relativeProfile r i j k ≤ 2/3 := by
  sorry

theorem unanimous_gap {r : ℝ} (hr : 0 < r) {n : ℕ} (hn : 0 < n) :
    informativeBootstrap n 0 0 - relativeProfile r n 0 0 = 2/(r^n+2) := by
  sorry

theorem long_unanimous_gap {n : ℕ} (hn : 0 < n) {K : ℝ} (hK : 1 < K) :
    2*(K-1)/(3*K-2) ≤
      informativeBootstrap n 0 0 - relativeProfile (1+1/(K*n)) n 0 0 := by
  sorry

theorem exponential_failure_separation {r : ℝ} (hr : 0 < r)
    {m : ℕ} (hm : 0 < m) :
    (r/27)^m * (1-relativeProfile r (2*m) m 0) ≤
      2*(1-twoThirdsBootstrap m) := by
  sorry

theorem binomial_normalized (n : ℕ) (p : ℝ) :
    ∑ j ∈ range (n+1), binomialWeight n j p = 1 := by
  sorry

theorem binary_failure_bounds {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) :
    0 ≤ binaryFailure n p ∧ binaryFailure n p ≤ 1 := by
  sorry

theorem tie_event_lower {m : ℕ} (hm : 0 < m) :
    (1/2:ℝ) * ((6*m).choose (3*m):ℝ) * (2/9:ℝ)^(3*m) ≤
      binaryFailure (6*m) (2/3) := by
  sorry

theorem tie_polynomial_lower {m : ℕ} (hm : 0 < m) :
    (8/9:ℝ)^(3*m) / (2*(6*m+1:ℕ)) ≤ binaryFailure (6*m) (2/3) := by
  sorry

theorem sharp_exponential_failure {r : ℝ} (hr : 0 < r) {m : ℕ} (hm : 0 < m) :
    (r^2*(8/9:ℝ)^3)^m * (1-relativeProfile r (4*m) (2*m) 0) ≤
      4*(6*m+1:ℕ)*binaryFailure (6*m) (2/3) := by
  sorry

theorem complement_symmetry (x y : ℝ) (a b c d : Bool) :
    rawPattern x y a b c d = rawPattern x y (!a) (!b) (!c) (!d) := by
  sorry

theorem small_contrast_admissible {u : ℝ} (hu : 0 < u) (hu1 : u < 16/9) :
    0 < 1-9*u/16 ∧ 1-9*u/16 < 1 := by
  sorry

theorem sharp_gap_arbitrary_length {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 1 < K ∧
      2/3-ε < informativeBootstrap n 0 0 - relativeProfile (1+1/(K*n)) n 0 0 := by
  sorry

theorem bootstrap_binary_formula (p q : ℝ) (n i j k : ℕ) :
    bootstrapRec p q 0 n i j k =
      ∑ a ∈ range (n+1), (n.choose a:ℝ) *
        (p^a*q^(n-a)*vote0 (i+a) (j+(n-a)) k) := by
  sorry

theorem binary_failure_eq_recursion (n : ℕ) (p : ℝ) :
    binaryFailure n p = 1-bootstrapRec p (1-p) 0 n 0 0 0 := by
  sorry

theorem binary_empirical_failure {i j : ℕ} (hn : 0 < i+j) :
    binaryFailure (i+j) ((i:ℝ)/(i+j)) = 1-informativeBootstrap i j 0 := by
  sorry

theorem sharp_exponential_bootstrap {r : ℝ} (hr : 0 < r) {m : ℕ} (hm : 0 < m) :
    (r^2*(8/9:ℝ)^3)^m * (1-relativeProfile r (4*m) (2*m) 0) ≤
      4*(6*m+1:ℕ)*(1-informativeBootstrap (4*m) (2*m) 0) := by
  sorry
end
end BootstrapCalibrationChallenge
