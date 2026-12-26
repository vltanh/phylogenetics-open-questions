import BootstrapCalibration.Main

namespace BootstrapCalibrationChallenge

open Finset
open BootstrapCalibration
noncomputable section

theorem quartet_classes (x y : ℝ) :
    pairPattern x y false false false false = constantBase x - shift x y ∧
    pairPattern x y false false true true = splitBase x + shift x y ∧
    pairPattern x y false true false true = splitBase x ∧
    pairPattern x y false true true false = splitBase x ∧
    pairPattern x y false false false true = singletonBase x ∧
    pairPattern x y false false true false = singletonBase x ∧
    pairPattern x y false true false false = singletonBase x ∧
    pairPattern x y true false false false = singletonBase x := by
  apply BootstrapCalibration.quartet_classes <;> assumption

theorem class_normalization (x z : ℝ) :
    (constantBase x-z) + (splitBase x+z) + 2*splitBase x +
      4*singletonBase x = 1 := by
  apply BootstrapCalibration.class_normalization <;> assumption

theorem rawPattern_pos {x y : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hy0 : 0 < y) (hy1 : y < 1) (a b c d : Bool) :
    0 < rawPattern x y a b c d := by
  apply BootstrapCalibration.rawPattern_pos <;> assumption

theorem contrast_gt_one {x y : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hy0 : 0 < y) (hy1 : y < 1) : 1 < contrast x y := by
  apply BootstrapCalibration.contrast_gt_one <;> assumption

theorem finite_parameter_witness :
    splitBase (9/10) = 361/80000 ∧
    shift (9/10) (1/2) = 81/400 ∧
    contrast (9/10) (1/2) = 16561/361 ∧
    (27:ℝ) < 16561/361 := by
  apply BootstrapCalibration.finite_parameter_witness <;> assumption

theorem small_contrast_realization (u : ℝ) :
    contrast (1/2) (1 - 9*u/16) = 1 + u := by
  apply BootstrapCalibration.small_contrast_realization <;> assumption

theorem likelihood_factorization (b r : ℝ) (i j k : ℕ) :
    likelihood0 b r i j k = b^(i+j+k) * r^i ∧
    likelihood1 b r i j k = b^(i+j+k) * r^j ∧
    likelihood2 b r i j k = b^(i+j+k) * r^k := by
  apply BootstrapCalibration.likelihood_factorization <;> assumption

theorem profile_informative {b r R : ℝ} (hb : 0 ≤ b)
    (hr : 0 ≤ r) (hrR : r ≤ R) (i j k : ℕ) :
    likelihood0 b r i j k ≤ likelihood0 b R i j k := by
  apply BootstrapCalibration.profile_informative <;> assumption

theorem normalized_likelihood {b r : ℝ} (hb : 0 < b) (hr : 0 < r)
    (i j k : ℕ) :
    likelihood0 b r i j k /
      (likelihood0 b r i j k + likelihood1 b r i j k + likelihood2 b r i j k) =
      relativeProfile r i j k := by
  apply BootstrapCalibration.normalized_likelihood <;> assumption

theorem profile_solver {a b h c k : ℝ}
    (hh : 0 ≤ h) (ha : h < a) (hb : 0 < b) (hc : 0 ≤ c) (hk : 0 ≤ k) :
    profilePoint a b h c k ∈ Set.Icc (0:ℝ) h ∧
    ∀ z ∈ Set.Icc (0:ℝ) h,
      logObjective a b c k z ≤ logObjective a b c k (profilePoint a b h c k) := by
  apply BootstrapCalibration.profile_solver <;> assumption

theorem inactive_profile {a b h c k : ℝ} (hD : a*k-b*c ≤ 0) :
    profileLog a b h c k = c*Real.log a := by
  apply BootstrapCalibration.inactive_profile <;> assumption

theorem active_profile {a b h c k : ℝ}
    (hh : 0 < h) (ha : h < a) (hb : 0 < b) (hc : 0 ≤ c) (hk : 0 ≤ k)
    (hD : 0 < a*k-b*c) : c*Real.log a < profileLog a b h c k := by
  apply BootstrapCalibration.active_profile <;> assumption

theorem active_profile_order {a b h c k l : ℝ}
    (hh : 0 < h) (ha : h < a) (hb : 0 < b) (hc : 0 ≤ c)
    (hl : 0 ≤ l) (hlk : l < k) (hD : 0 < a*k-b*c) :
    profileLog a b h c l < profileLog a b h c k := by
  apply BootstrapCalibration.active_profile_order <;> assumption

theorem unanimous_bootstrap {n : ℕ} (hn : 0 < n) :
    informativeBootstrap n 0 0 = 1 := by
  apply BootstrapCalibration.unanimous_bootstrap <;> assumption

theorem selected_profile_bounds {r : ℝ} (hr : 1 ≤ r) (i j k : ℕ)
    (hj : j ≤ i) (hk : k ≤ i) :
    (1/3:ℝ) ≤ relativeProfile r i j k ∧ relativeProfile r i j k ≤ 1 := by
  apply BootstrapCalibration.selected_profile_bounds <;> assumption

theorem one_sided_gap_upper {r p q s : ℝ} (hr : 1 ≤ r)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : 0 ≤ s) (hsum : p+q+s=1)
    (n i j k : ℕ) (hj : j ≤ i) (hk : k ≤ i) :
    bootstrapRec p q s n 0 0 0 - relativeProfile r i j k ≤ 2/3 := by
  apply BootstrapCalibration.one_sided_gap_upper <;> assumption

theorem unanimous_gap {r : ℝ} (hr : 0 < r) {n : ℕ} (hn : 0 < n) :
    informativeBootstrap n 0 0 - relativeProfile r n 0 0 = 2/(r^n+2) := by
  apply BootstrapCalibration.unanimous_gap <;> assumption

theorem long_unanimous_gap {n : ℕ} (hn : 0 < n) {K : ℝ} (hK : 1 < K) :
    2*(K-1)/(3*K-2) ≤
      informativeBootstrap n 0 0 - relativeProfile (1+1/(K*n)) n 0 0 := by
  apply BootstrapCalibration.long_unanimous_gap <;> assumption

theorem exponential_failure_separation {r : ℝ} (hr : 0 < r)
    {m : ℕ} (hm : 0 < m) :
    (r/27)^m * (1-relativeProfile r (2*m) m 0) ≤
      2*(1-twoThirdsBootstrap m) := by
  apply BootstrapCalibration.exponential_failure_separation <;> assumption

theorem binomial_normalized (n : ℕ) (p : ℝ) :
    ∑ j ∈ range (n+1), binomialWeight n j p = 1 := by
  apply BootstrapCalibration.binomial_normalized <;> assumption

theorem binary_failure_bounds {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) :
    0 ≤ binaryFailure n p ∧ binaryFailure n p ≤ 1 := by
  apply BootstrapCalibration.binary_failure_bounds <;> assumption

theorem tie_event_lower {m : ℕ} (hm : 0 < m) :
    (1/2:ℝ) * ((6*m).choose (3*m):ℝ) * (2/9:ℝ)^(3*m) ≤
      binaryFailure (6*m) (2/3) := by
  apply BootstrapCalibration.tie_event_lower <;> assumption

theorem tie_polynomial_lower {m : ℕ} (hm : 0 < m) :
    (8/9:ℝ)^(3*m) / (2*(6*m+1:ℕ)) ≤ binaryFailure (6*m) (2/3) := by
  apply BootstrapCalibration.tie_polynomial_lower <;> assumption

theorem sharp_exponential_failure {r : ℝ} (hr : 0 < r) {m : ℕ} (hm : 0 < m) :
    (r^2*(8/9:ℝ)^3)^m * (1-relativeProfile r (4*m) (2*m) 0) ≤
      4*(6*m+1:ℕ)*binaryFailure (6*m) (2/3) := by
  apply BootstrapCalibration.sharp_exponential_failure <;> assumption

theorem complement_symmetry (x y : ℝ) (a b c d : Bool) :
    rawPattern x y a b c d = rawPattern x y (!a) (!b) (!c) (!d) := by
  apply BootstrapCalibration.complement_symmetry <;> assumption

theorem small_contrast_admissible {u : ℝ} (hu : 0 < u) (hu1 : u < 16/9) :
    0 < 1-9*u/16 ∧ 1-9*u/16 < 1 := by
  apply BootstrapCalibration.small_contrast_admissible <;> assumption

theorem sharp_gap_arbitrary_length {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 1 < K ∧
      2/3-ε < informativeBootstrap n 0 0 - relativeProfile (1+1/(K*n)) n 0 0 := by
  apply BootstrapCalibration.sharp_gap_arbitrary_length <;> assumption

theorem bootstrap_binary_formula (p q : ℝ) (n i j k : ℕ) :
    bootstrapRec p q 0 n i j k =
      ∑ a ∈ range (n+1), (n.choose a:ℝ) *
        (p^a*q^(n-a)*vote0 (i+a) (j+(n-a)) k) := by
  apply BootstrapCalibration.bootstrap_binary_formula <;> assumption

theorem binary_failure_eq_recursion (n : ℕ) (p : ℝ) :
    binaryFailure n p = 1-bootstrapRec p (1-p) 0 n 0 0 0 := by
  apply BootstrapCalibration.binary_failure_eq_recursion <;> assumption

theorem binary_empirical_failure {i j : ℕ} (hn : 0 < i+j) :
    binaryFailure (i+j) ((i:ℝ)/(i+j)) = 1-informativeBootstrap i j 0 := by
  apply BootstrapCalibration.binary_empirical_failure <;> assumption

theorem sharp_exponential_bootstrap {r : ℝ} (hr : 0 < r) {m : ℕ} (hm : 0 < m) :
    (r^2*(8/9:ℝ)^3)^m * (1-relativeProfile r (4*m) (2*m) 0) ≤
      4*(6*m+1:ℕ)*(1-informativeBootstrap (4*m) (2*m) 0) := by
  apply BootstrapCalibration.sharp_exponential_bootstrap <;> assumption
end
end BootstrapCalibrationChallenge
