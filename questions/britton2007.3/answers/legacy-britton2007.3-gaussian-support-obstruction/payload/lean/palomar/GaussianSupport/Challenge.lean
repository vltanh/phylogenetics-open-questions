import Mathlib

/- Independent statement environment; deliberate challenge holes only. -/

-- BEGIN COPY Defs.lean
noncomputable section
open scoped BigOperators
open MeasureTheory

namespace GaussianSupport

abbrev Pattern := Fin 16
abbrev Topology := Fin 3

/-- Binary patterns in lexicographic order. -/
def patterns : Pattern → Bool × Bool × Bool × Bool :=
  ![(false, false, false, false), (false, false, false, true),
    (false, false, true, false), (false, false, true, true),
    (false, true, false, false), (false, true, false, true),
    (false, true, true, false), (false, true, true, true),
    (true, false, false, false), (true, false, false, true),
    (true, false, true, false), (true, false, true, true),
    (true, true, false, false), (true, true, false, true),
    (true, true, true, false), (true, true, true, true)]

/-- The 50-site data set; every pattern is present. -/
def counts : Pattern → ℕ := ![5, 3, 3, 4, 3, 2, 2, 3, 3, 2, 2, 3, 4, 3, 3, 5]

/-- CFN transition probability in fidelity coordinates. -/
def transition (a : ℝ) (u v : Bool) : ℝ :=
  if u = v then (1 + a) / 2 else (1 - a) / 2

/-- Direct summation over the two binary internal states, root distribution uniform. -/
def rawCFN (a x : ℝ) (b₁ b₂ b₃ b₄ : Bool) : ℝ :=
  (transition x false false * transition a false b₁ * transition a false b₂ *
      transition a false b₃ * transition a false b₄ +
   transition x false true * transition a false b₁ * transition a false b₂ *
      transition a true b₃ * transition a true b₄ +
   transition x true false * transition a true b₁ * transition a true b₂ *
      transition a false b₃ * transition a false b₄ +
   transition x true true * transition a true b₁ * transition a true b₂ *
      transition a true b₃ * transition a true b₄) / 2

/-- Topologies 0,1,2 have splits 12|34, 13|24, 14|23 respectively. -/
def cfnProbability (a x : ℝ) (t : Topology) (p : Pattern) : ℝ :=
  let b := patterns p
  ![rawCFN a x b.1 b.2.1 b.2.2.1 b.2.2.2,
    rawCFN a x b.1 b.2.2.1 b.2.1 b.2.2.2,
    rawCFN a x b.1 b.2.2.2 b.2.1 b.2.2.1] t

/-- The same CFN family with squared pendant fidelity 1/5, written rationally. -/
def probability (t : Topology) (x : ℝ) (p : Pattern) : ℝ :=
  let c := (9 + 5 * x) / 100
  let a := (9 - 5 * x) / 100
  let b : ℝ := 4 / 100
  let s : ℝ := 6 / 100
  ![![c, s, s, a, s, b, b, s, s, b, b, s, a, s, s, c],
    ![c, s, s, b, s, a, b, s, s, b, a, s, b, s, s, c],
    ![c, s, s, b, s, b, a, s, s, a, b, s, b, s, s, c]] t p

def dataLikelihood (t : Topology) (x : ℝ) : ℝ :=
  ∏ p : Pattern, probability t x p ^ counts p

/-- The omitted factor is positive, common to every topology and every x. -/
def commonScale : ℝ := 6 ^ 24 / 100 ^ 50

def likelihood₀ (x : ℝ) : ℝ := (9 + 5 * x) ^ 10 * (9 - 5 * x) ^ 8 * 4 ^ 8
def likelihood₁ (x : ℝ) : ℝ := (9 + 5 * x) ^ 10 * (9 - 5 * x) ^ 4 * 4 ^ 12
def likelihood (t : Topology) (x : ℝ) : ℝ :=
  ![likelihood₀ x, likelihood₁ x, likelihood₁ x] t

def peak₀ : ℝ := 10995116277760000000000
def peak₁ : ℝ := 982550754314370479554560000000000 / 678223072849
def peak : Topology → ℝ := ![peak₀, peak₁, peak₁]
def mode : Topology → ℝ := ![1 / 5, 27 / 35, 27 / 35]

/-- Uniform internal fidelity and equal topology priors. -/
def evidence (t : Topology) : ℝ := ∫ x in (0 : ℝ)..1, likelihood t x

def mass₀ : ℝ := 341754296513233838738571264 / 46189
def mass₁ : ℝ := 3236057482560139593515008 / 3003

def profileSupport (t : Topology) : ℝ := peak t / ∑ j : Topology, peak j
def posteriorSupport (t : Topology) : ℝ := evidence t / ∑ j : Topology, evidence j

/-- Multiplicative error at most 1/40, relative to a positive reference value. -/
def RelativeApprox (reference approximate : ℝ) : Prop :=
  (39 / 40 : ℝ) * reference ≤ approximate ∧ approximate ≤ (41 / 40 : ℝ) * reference

end GaussianSupport
-- END COPY Defs.lean

-- BEGIN COPY RobustDefs.lean
noncomputable section
open scoped BigOperators
open MeasureTheory

namespace GaussianSupport

/-- Likelihood kernels after common CFN factors have been removed. -/
def gKernel (s : ℕ) (v x : ℝ) : ℝ := (1 + v * x) ^ 10 * (1 - v * x) ^ s

def k8 : ℝ := (10 / 9) ^ 10 * (8 / 9) ^ 8
def k4 : ℝ := (10 / 7) ^ 10 * (4 / 7) ^ 4

def gMass (s : ℕ) (v : ℝ) : ℝ := ∫ x in (0 : ℝ)..1, gKernel s v x

def coefficients8 : Fin 19 → ℝ :=
  ![1,
    2,
    -7,
    -16,
    20,
    56,
    -28,
    -112,
    14,
    140,
    14,
    -112,
    -28,
    56,
    20,
    -16,
    -7,
    2,
    1]

def coefficients4 : Fin 19 → ℝ :=
  ![1,
    6,
    11,
    -4,
    -39,
    -38,
    27,
    72,
    27,
    -38,
    -39,
    -4,
    11,
    6,
    1,
    0,
    0,
    0,
    0]

def gPolynomial (c : Fin 19 → ℝ) (v x : ℝ) : ℝ :=
  ∑ i : Fin 19, c i * v ^ i.val * x ^ i.val

def gPrimitive (c : Fin 19 → ℝ) (v x : ℝ) : ℝ :=
  ∑ i : Fin 19, (c i * v ^ i.val / (i.val + 1 : ℝ)) * x ^ (i.val + 1)

def gIntegral (c : Fin 19 → ℝ) (v : ℝ) : ℝ :=
  ∑ i : Fin 19, c i * v ^ i.val / (i.val + 1 : ℝ)

def robustCoefficient : Fin 19 → ℝ :=
  ![705475330924333451749646478101395773042737726726138102940759,
    64937817472176245656622214366506594973649265603269035399488100,
    951422010729175113298248827473855669269884656754609104980090000,
    6931714420955630089513563938624987121531758839155061195761000000,
    31844577695594863291544793778437124156255083625583751615540000000,
    102299552324630818931232271716855906436422749155131690906000000000,
    243101566818123726808249372836285636023187003335443379400000000000,
    442075897633865704614284212331927557555262378081385060000000000000,
    628376240430874415424699960172320425518826022694194000000000000000,
    707297339690017915009309110034541509797000541593000000000000000000,
    634798271536911997252552981926249728410506777300000000000000000000,
    455010161563950768677357011087914550128644970000000000000000000000,
    259484903902216749479629338019559067909813000000000000000000000000,
    116526245347100876562811256137498979597700000000000000000000000000,
    40412279816845645453162957657201598658000000000000000000000000000,
    10464728409116089983375630477643924200000000000000000000000000000,
    1907047876975731083912748671678580000000000000000000000000000000,
    218241588296852373932718510042000000000000000000000000000000000,
    11803222731035823360341725800000000000000000000000000000000000]

def robustDenominator : ℝ := 17222135727512061548330971879556469558984375000000000000000000

def robustBernstein (u : ℝ) : ℝ :=
  ∑ i : Fin 19, robustCoefficient i * u ^ i.val * (1 - u) ^ (18 - i.val)

/-- Supports for the scaled CFN family with the same 50-site counts. -/
def robustProfile (v : ℝ) : ℝ := k8 / (k8 + 2 * (1 - v) ^ 4 * k4)
def robustPosterior (v : ℝ) : ℝ :=
  gMass 8 v / (gMass 8 v + 2 * (1 - v) ^ 4 * gMass 4 v)

end GaussianSupport
-- END COPY RobustDefs.lean

-- BEGIN COPY FamilyDefs.lean
noncomputable section
open scoped BigOperators

namespace GaussianSupport

def familyA (q : ℝ) : ℝ := (1 + q) ^ 2
def familyB (q : ℝ) : ℝ := 4 * q
def familyC (q : ℝ) : ℝ := (1 - q) ^ 2
def familyD (q : ℝ) : ℝ := 1 - q ^ 2
def familyParameter (q : ℝ) : ℝ := familyB q / familyA q

/-- The full CFN family as the squared pendant fidelity q varies. -/
def familyProbability (t : Topology) (q x : ℝ) (p : Pattern) : ℝ :=
  let c := (familyA q + familyB q * x) / 16
  let a := (familyA q - familyB q * x) / 16
  let b := familyC q / 16
  let s := familyD q / 16
  ![![c, s, s, a, s, b, b, s, s, b, b, s, a, s, s, c],
    ![c, s, s, b, s, a, b, s, s, b, a, s, b, s, s, c],
    ![c, s, s, b, s, b, a, s, s, a, b, s, b, s, s, c]] t p

def familyDataLikelihood (t : Topology) (q x : ℝ) : ℝ :=
  ∏ p : Pattern, familyProbability t q x p ^ counts p

def familyRawLikelihood (t : Topology) (q x : ℝ) : ℝ :=
  ![(familyA q + familyB q * x) ^ 10 * (familyA q - familyB q * x) ^ 8 * familyC q ^ 8,
    (familyA q + familyB q * x) ^ 10 * (familyA q - familyB q * x) ^ 4 * familyC q ^ 12,
    (familyA q + familyB q * x) ^ 10 * (familyA q - familyB q * x) ^ 4 * familyC q ^ 12] t

def normalizedFamilyLikelihood (t : Topology) (v x : ℝ) : ℝ :=
  ![gKernel 8 v x, (1 - v) ^ 4 * gKernel 4 v x,
    (1 - v) ^ 4 * gKernel 4 v x] t

def familyScale (q : ℝ) : ℝ :=
  familyD q ^ 24 / 16 ^ 50 * familyA q ^ 18 * familyC q ^ 8

end GaussianSupport
-- END COPY FamilyDefs.lean

noncomputable section
open scoped BigOperators
open GaussianSupport

namespace GaussianSupportChallenge

theorem pendant_exists : ∃ a : ℝ, 0 < a ∧ a < 1 ∧ a ^ 2 = 1 / 5 := by
  sorry

theorem cfn_bridge (a x : ℝ) (ha : a ^ 2 = 1 / 5) (t : Topology) (p : Pattern) :
    cfnProbability a x t p = probability t x p := by
  sorry

theorem probability_sum (t : Topology) (x : ℝ) :
    ∑ p : Pattern, probability t x p = 1 := by
  sorry

theorem probability_positive (t : Topology) (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (p : Pattern) : 0 < probability t x p := by
  sorry

theorem counts_positive (p : Pattern) : 0 < counts p := by
  sorry

theorem counts_sum : ∑ p : Pattern, counts p = 50 := by
  sorry

theorem exact_expected_counts (p : Pattern) :
    probability 0 (1 / 5) p = (counts p : ℝ) / 50 := by
  sorry

theorem positive_common_scale : 0 < commonScale := by
  sorry

theorem likelihood_factor (t : Topology) (x : ℝ) :
    dataLikelihood t x = commonScale * likelihood t x := by
  sorry

theorem weighted_peak_le (r s : ℕ) (u v p q : ℝ)
    (hu : 0 < u) (hv : 0 < v) (hp : 0 < p) (hq : 0 < q)
    (hbalance : (r : ℝ) * (u / p - 1) + (s : ℝ) * (v / q - 1) = 0) :
    u ^ r * v ^ s ≤ p ^ r * q ^ s := by
  sorry

theorem weighted_peak_lt (r s : ℕ) (u v p q : ℝ)
    (hrpos : 0 < r) (hu : 0 < u) (hv : 0 < v) (hp : 0 < p) (hq : 0 < q)
    (hbalance : (r : ℝ) * (u / p - 1) + (s : ℝ) * (v / q - 1) = 0)
    (hne : u ≠ p) : u ^ r * v ^ s < p ^ r * q ^ s := by
  sorry

theorem profile_maxima (t : Topology) :
    mode t ∈ Set.Ioo (0 : ℝ) 1 ∧
    (∀ x ∈ Set.Icc (0 : ℝ) 1, likelihood t x ≤ peak t) ∧
    (∀ x ∈ Set.Icc (0 : ℝ) 1, likelihood t x = peak t ↔ x = mode t) := by
  sorry

theorem evidence_exact (t : Topology) :
    evidence t = ![mass₀, mass₁, mass₁] t := by
  sorry

theorem same_unique_best (t : Topology) (ht : t ≠ 0) :
    peak t < peak 0 ∧ evidence t < evidence 0 := by
  sorry

theorem profile_support_exact :
    profileSupport 0 = (86812553324672 : ℝ) / 109689345779633 := by
  sorry

theorem posterior_support_exact :
    posteriorSupport 0 =
      (109509891155668802086029 : ℝ) / 141408284919918224959117 := by
  sorry

theorem support_reversal : posteriorSupport 0 < profileSupport 0 := by
  sorry

theorem gap_lower_bound : (17 : ℝ) / 1000 < profileSupport 0 - posteriorSupport 0 := by
  sorry

theorem normalized_mass_reversal : mass₀ / peak₀ < mass₁ / peak₁ := by
  sorry

theorem family_cfn_bridge (a q x : ℝ) (ha : a ^ 2 = q) (t : Topology) (p : Pattern) :
    cfnProbability a x t p = familyProbability t q x p := by
  sorry

theorem family_pendant_exists (q : ℝ) (hq₀ : 0 < q) (hq₁ : q < 1) :
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧ a ^ 2 = q := by
  sorry

theorem family_probability_sum (t : Topology) (q x : ℝ) :
    ∑ p : Pattern, familyProbability t q x p = 1 := by
  sorry

theorem family_probability_positive (t : Topology) (q x : ℝ)
    (hq₀ : 0 < q) (hq₁ : q < 1) (hx : x ∈ Set.Icc (0 : ℝ) 1) (p : Pattern) :
    0 < familyProbability t q x p := by
  sorry

theorem family_normalization (t : Topology) (q x : ℝ) (hA : familyA q ≠ 0) :
    familyDataLikelihood t q x =
      familyScale q * normalizedFamilyLikelihood t (familyParameter q) x := by
  sorry

theorem family_scale_positive (q : ℝ) (hq₀ : 0 < q) (hq₁ : q < 1) :
    0 < familyScale q := by
  sorry

theorem family_parameter_range (q : ℝ) (hq₀ : (3 : ℝ) / 17 ≤ q) (hq₁ : q < 1) :
    (51 : ℝ) / 100 ≤ familyParameter q ∧ familyParameter q < 1 := by
  sorry

theorem gMass8_integral (v : ℝ) : gMass 8 v = gIntegral coefficients8 v := by
  sorry

theorem gMass4_integral (v : ℝ) : gMass 4 v = gIntegral coefficients4 v := by
  sorry

theorem robust_bernstein_identity (v : ℝ) :
    k8 * gMass 4 v - k4 * gMass 8 v =
      robustBernstein ((100 * v - 51) / 49) / robustDenominator := by
  sorry

theorem robust_coefficient_positive (i : Fin 19) : 0 < robustCoefficient i := by
  sorry

theorem kernel_mass_reversal {v : ℝ} (hv0 : 51 / 100 ≤ v) (hv1 : v ≤ 1) :
    gMass 8 v / k8 < gMass 4 v / k4 := by
  sorry

theorem kernel8_peak {v : ℝ} (hv0 : 51 / 100 ≤ v) (hv1 : v < 1) :
    1 / (9 * v) ∈ Set.Ioo (0 : ℝ) 1 ∧
    gKernel 8 v (1 / (9 * v)) = k8 ∧
    ∀ x ∈ Set.Icc (0 : ℝ) 1, gKernel 8 v x ≤ k8 := by
  sorry

theorem kernel4_peak {v : ℝ} (hv0 : 51 / 100 ≤ v) (hv1 : v < 1) :
    3 / (7 * v) ∈ Set.Ioo (0 : ℝ) 1 ∧
    gKernel 4 v (3 / (7 * v)) = k4 ∧
    ∀ x ∈ Set.Icc (0 : ℝ) 1, gKernel 4 v x ≤ k4 := by
  sorry

theorem continuum_same_unique_best (q : ℝ) (hq₀ : (3 : ℝ) / 17 ≤ q) (hq₁ : q < 1) :
    (1 - familyParameter q) ^ 4 * k4 < k8 ∧
    (1 - familyParameter q) ^ 4 * gMass 4 (familyParameter q) <
      gMass 8 (familyParameter q) := by
  sorry

theorem continuum_support_reversal (q : ℝ) (hq₀ : (3 : ℝ) / 17 ≤ q) (hq₁ : q < 1) :
    robustPosterior (familyParameter q) < robustProfile (familyParameter q) := by
  sorry

theorem no_close_B_surrogate (p₀ p₁ m₀ m₁ : ℝ)
    (hp₀ : RelativeApprox peak₀ p₀) (hp₁ : RelativeApprox peak₁ p₁)
    (hm₀ : RelativeApprox mass₀ m₀) (hm₁ : RelativeApprox mass₁ m₁) :
    ¬p₀ * m₁ ≤ m₀ * p₁ := by
  sorry

end GaussianSupportChallenge
