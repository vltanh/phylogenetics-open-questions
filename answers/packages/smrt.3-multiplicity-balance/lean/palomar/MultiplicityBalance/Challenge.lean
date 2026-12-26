import Mathlib

set_option autoImplicit false

noncomputable section

namespace MultiplicityBalance

open scoped BigOperators

structure Weights (L : Type*) [Fintype L] where
  value : L → ℝ
  nonneg : ∀ l, 0 ≤ value l
  total : ∑ l, value l = 1

def mean {L : Type*} [Fintype L] (p : Weights L) (x : L → ℝ) : ℝ :=
  ∑ l, p.value l * x l

/-- Positive-part total variation; normalized weights make this half the L1 distance. -/
def imbalance {L : Type*} [Fintype L] (p q : Weights L) : ℝ :=
  ∑ l, max (p.value l - q.value l) 0

def extremalLevel {L : Type*} [Fintype L] (p q : Weights L)
    (lo hi : ℝ) (l : L) : ℝ :=
  if q.value l < p.value l then hi else lo

def rateChoice {L : Type*} [Fintype L] (p q : Weights L) (l : L) : Bool :=
  decide (q.value l < p.value l)

def rate (b : Bool) : ℝ := if b then 2 else 1

/-- Pairwise mismatch at common terminal age log 2, coalescence rate 1. -/
def baseMismatch (b : Bool) : ℝ := if b then 11 / 24 else 3 / 8

def baseCorrelation (b : Bool) : ℝ := if b then 1 / 12 else 1 / 4

def crossMismatch (b : Bool) (f : ℝ) : ℝ :=
  baseMismatch b + baseCorrelation b / 2 * (1 - Real.exp (-rate b * f))

/-- Standard pairwise MSC+CFN formula with coalescence rate one and decay h. -/
def mscMismatch (h t : ℝ) : ℝ :=
  (1 - Real.exp (-h * t) / (1 + h)) / 2

def UniversallyPreserves {L : Type*} [Fintype L] (p q : Weights L) : Prop :=
  ∀ (b : L → Bool) (f : ℝ), 0 < f →
    mean p (fun l => baseMismatch (b l)) <
      mean q (fun l => crossMismatch (b l) f)

def pairMass {S L : Type*} (counts : S → L → ℝ) (lengths : L → ℝ)
    (a b : S) (l : L) : ℝ := lengths l * counts a l * counts b l

def pairTotal {S L : Type*} [Fintype L] (counts : S → L → ℝ)
    (lengths : L → ℝ) (a b : S) : ℝ := ∑ l, pairMass counts lengths a b l

def pairProfile {S L : Type*} [Fintype L] (counts : S → L → ℝ)
    (lengths : L → ℝ) (a b : S) (l : L) : ℝ :=
  pairMass counts lengths a b l / pairTotal counts lengths a b

def pairWeights {S L : Type*} [Fintype L] [Nonempty L]
    (counts : S → L → ℝ) (lengths : L → ℝ)
    (hc : ∀ a l, 0 < counts a l) (hk : ∀ l, 0 < lengths l)
    (a b : S) : Weights L := by
  have hZ : 0 < pairTotal counts lengths a b :=
    Finset.sum_pos (fun l _ => mul_pos (mul_pos (hk l) (hc a l)) (hc b l))
      Finset.univ_nonempty
  exact {
    value := pairProfile counts lengths a b
    nonneg := fun l => (div_pos
      (mul_pos (mul_pos (hk l) (hc a l)) (hc b l)) hZ).le
    total := by
      simp only [pairProfile, ← Finset.sum_div]
      exact div_self hZ.ne'
  }

def BalancedCounts {S L : Type*} [Fintype L] (counts : S → L → ℝ)
    (lengths : L → ℝ) : Prop :=
  ∀ a b c, a ≠ b → a ≠ c → b ≠ c →
    pairProfile counts lengths a b = pairProfile counts lengths a c

def RankOneCounts {S L : Type*} (counts : S → L → ℝ) : Prop :=
  ∀ a b l t, counts a l * counts b t = counts a t * counts b l

def SeparableCounts {S L : Type*} (counts : S → L → ℝ) : Prop :=
  ∃ u : S → ℝ, ∃ v : L → ℝ,
    (∀ a, 0 < u a) ∧ (∀ l, 0 < v l) ∧ ∀ a l, counts a l = u a * v l

def alleleCount {I A : Type*} [Fintype I] [DecidableEq A]
    (sample : I → A) (a : A) : ℝ := ∑ i, if sample i = a then 1 else 0

def tensorCount {I J K A : Type*} [Fintype I] [Fintype J] [Fintype K]
    [DecidableEq A] (x : I → A) (y : J → A) (z : K → A) (a b c : A) : ℝ :=
  alleleCount x a * alleleCount y b * alleleCount z c

def literalScore {I J K A : Type*} [Fintype I] [Fintype J] [Fintype K]
    (x : I → A) (y : J → A) (z : K → A) (score : A → A → A → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, score (x i) (y j) (z k)

def contractedScore {I J K A : Type*} [Fintype I] [Fintype J] [Fintype K]
    [Fintype A] [DecidableEq A] (x : I → A) (y : J → A) (z : K → A)
    (score : A → A → A → ℝ) : ℝ :=
  ∑ a, ∑ b, ∑ c, tensorCount x y z a b c * score a b c

/-- The four complementary-pattern orbit probabilities of a clock-CFN triple. -/
def clockOrbit (A B C : ℝ) : Fin 4 → ℝ :=
  fun i => if i = 0 then A else if i = 1 then B else C

def correlationOrbit (x y : ℝ) : Fin 4 → ℝ :=
  clockOrbit ((1 + x + 2 * y) / 4) ((1 + x - 2 * y) / 4) ((1 - x) / 4)

def finiteLogScore {I : Type*} [Fintype I] (p q : I → ℝ) : ℝ :=
  ∑ i, p i * Real.log (q i)

def orbitLogScore (a b c d A B C : ℝ) : ℝ :=
  a * Real.log A + b * Real.log B + (c + d) * Real.log C

def cfnTransition (r : ℝ) (a b : Bool) : ℝ :=
  if a = b then (1 + r) / 2 else (1 - r) / 2

/-- Literal rooted pruning with edge fidelities b,a,a,a*b. The last product
is precisely the clock condition on root-to-tip fidelities. -/
def clockPattern (a b : ℝ) (x y z : Bool) : ℝ :=
  (1 / 2 : ℝ) * ∑ r : Bool, ∑ v : Bool,
    cfnTransition b r v * cfnTransition a v x * cfnTransition a v y *
      cfnTransition (a * b) r z

/-- Exact three-bin pool-adjacent-violators fit; orbit counts sum to one.
Each output is A,B,C,C, with multiplicities 1,1,2. -/
def clockFit (a b c d : ℝ) : Fin 4 → ℝ :=
  if b ≤ a then
    if (c + d) / 2 ≤ b then clockOrbit a b ((c + d) / 2)
    else if (b + c + d) / 3 ≤ a then
      clockOrbit a ((b + c + d) / 3) ((b + c + d) / 3)
    else clockOrbit (1 / 4) (1 / 4) (1 / 4)
  else if (c + d) / 2 ≤ (a + b) / 2 then
    clockOrbit ((a + b) / 2) ((a + b) / 2) ((c + d) / 2)
  else clockOrbit (1 / 4) (1 / 4) (1 / 4)

def MLGood (a b c d : ℝ) : Prop :=
  b < a ∧ c < b ∧ d < b ∧ 0 < c ∧ 0 < d

def orbitTest (a b c d : ℝ) (j : Fin 5) : ℝ :=
  if j = 0 then a - b else if j = 1 then b - c else if j = 2 then b - d
  else if j = 3 then c else d

end MultiplicityBalance

namespace MultiplicityBalanceChallenge

open MultiplicityBalance MeasureTheory ProbabilityTheory Set
open scoped BigOperators

section

variable {L : Type*} [Fintype L]

theorem twice_imbalance (p q : Weights L) :
    2 * imbalance p q = ∑ l, |p.value l - q.value l| := by
  sorry

end

section

variable {L : Type*} [Fintype L]

theorem pooled_margin_bound (p q : Weights L) (u g : L → ℝ)
    (gamma D : ℝ) (hu : ∀ l, gamma ≤ u l ∧ u l ≤ D)
    (hg : ∀ l, gamma ≤ g l) :
    gamma - (D - gamma) * imbalance p q ≤ mean q u - mean p (fun l => u l - g l) := by
  sorry

end

section

variable {L : Type*} [Fintype L]

theorem sharp_margin (p q : Weights L) (gamma D : ℝ) :
    mean q (extremalLevel p q gamma D) -
      mean p (fun l => extremalLevel p q gamma D l - gamma) =
        gamma - (D - gamma) * imbalance p q := by
  sorry

end

section

variable {L : Type*} [Fintype L]

theorem strict_robustness_iff (p q : Weights L) (gamma D : ℝ) (h : gamma ≤ D) :
    (∀ u g : L → ℝ, (∀ l, gamma ≤ u l ∧ u l ≤ D) →
      (∀ l, gamma ≤ g l ∧ g l ≤ u l) →
      mean p (fun l => u l - g l) < mean q u) ↔
    0 < gamma - (D - gamma) * imbalance p q := by
  sorry

end

section


theorem msc_pair_integral {h : ℝ} (hh : 0 < h) (t : ℝ) :
    (∫ x : ℝ in Ioi 0,
      Real.exp (-x) * ((1 - Real.exp (-h * (t + x))) / 2)) =
      mscMismatch h t := by
  sorry

end

section

variable {L : Type*} [Fintype L]

theorem base_physical (b : Bool) :
    mscMismatch (rate b) (Real.log 2) = baseMismatch b := by
  sorry

end

section

variable {L : Type*} [Fintype L]

theorem cross_physical (b : Bool) (f : ℝ) :
    mscMismatch (rate b) (Real.log 2 + f) = crossMismatch b f := by
  sorry

end

section

variable {L : Type*} [Fintype L]

theorem chosen_reversal_bound (p q : Weights L) {f : ℝ} (hf : 0 ≤ f) :
    imbalance p q / 12 - f / 8 ≤
      mean p (fun l => baseMismatch (rateChoice p q l)) -
        mean q (fun l => crossMismatch (rateChoice p q l) f) := by
  sorry

end

section

variable {L : Type*} [Fintype L]

theorem constructive_reversal (p q : Weights L) (h : p.value ≠ q.value) :
    0 < imbalance p q / 3 ∧
    imbalance p q / 24 ≤
      mean p (fun l => baseMismatch (rateChoice p q l)) -
        mean q (fun l => crossMismatch (rateChoice p q l) (imbalance p q / 3)) := by
  sorry

end

section

variable {L : Type*} [Fintype L]

theorem universal_preservation_iff (p q : Weights L) :
    UniversallyPreserves p q ↔ p.value = q.value := by
  sorry

end

section

variable {L : Type*} [Fintype L]

theorem common_weight_repair (p : Weights L) (h : L → ℝ)
    (hh : ∀ l, 0 < h l) (t f : ℝ) (hf : 0 < f) :
    mean p (fun l => mscMismatch (h l) t) <
      mean p (fun l => mscMismatch (h l) (t + f)) := by
  sorry

end

section

variable {S L : Type*} [Fintype L] [Nonempty L]

theorem rank_one_iff_separable [Nonempty S] (counts : S → L → ℝ)
    (hc : ∀ a l, 0 < counts a l) :
    RankOneCounts counts ↔ SeparableCounts counts := by
  sorry

end

section

variable {S L : Type*} [Fintype L] [Nonempty L]

theorem balance_characterization [Fintype S] [DecidableEq S] [Nonempty S]
    (hS : 3 ≤ Fintype.card S) (counts : S → L → ℝ) (lengths : L → ℝ)
    (hc : ∀ a l, 0 < counts a l) (hk : ∀ l, 0 < lengths l) :
    BalancedCounts counts lengths ↔ SeparableCounts counts := by
  sorry

end

section

variable {S L : Type*} [Fintype L] [Nonempty L]

theorem universal_count_characterization [Fintype S] [DecidableEq S] [Nonempty S]
    (hS : 3 ≤ Fintype.card S) (counts : S → L → ℝ) (lengths : L → ℝ)
    (hc : ∀ a l, 0 < counts a l) (hk : ∀ l, 0 < lengths l) :
    (∀ a b c, a ≠ b → a ≠ c → b ≠ c →
      UniversallyPreserves (pairWeights counts lengths hc hk a b)
        (pairWeights counts lengths hc hk a c)) ↔ SeparableCounts counts := by
  sorry

end

section


theorem all_individual_score_contraction
    {I J K A : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype A] [DecidableEq A]
    (x : I → A) (y : J → A) (z : K → A) (score : A → A → A → ℝ) :
    contractedScore x y z score = literalScore x y z score := by
  sorry

end

section


theorem tensor_count_total
    {I J K A : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype A] [DecidableEq A]
    (x : I → A) (y : J → A) (z : K → A) :
    (∑ a, ∑ b, ∑ c, tensorCount x y z a b c) =
      (Fintype.card I : ℝ) * Fintype.card J * Fintype.card K := by
  sorry

end

section


theorem weighted_locus_contraction {L A : Type*} [Fintype L] [Fintype A] [DecidableEq A]
    {I J K : L → Type*} [∀ l, Fintype (I l)] [∀ l, Fintype (J l)] [∀ l, Fintype (K l)]
    (x : ∀ l, I l → A) (y : ∀ l, J l → A) (z : ∀ l, K l → A)
    (weights : L → ℝ) (score : A → A → A → ℝ) :
    (∑ l, weights l * contractedScore (x l) (y l) (z l) score) =
      ∑ l, weights l * literalScore (x l) (y l) (z l) score := by
  sorry

end

section


theorem tensor_multiplication_count {A : Type*} [Fintype A] :
    (∑ _a : A, ∑ _b : A, ∑ _c : A, (2 : ℕ)) = 2 * (Fintype.card A)^3 := by
  sorry

end

section


theorem cfn_likelihood_contrast (a b c d A B C : ℝ) :
    (a * Real.log A + b * Real.log B + (c + d) * Real.log C) -
      (a * Real.log A + c * Real.log B + (b + d) * Real.log C) =
        (b - c) * (Real.log B - Real.log C) := by
  sorry

end

section


theorem cfn_likelihood_dominance (a b c d A B C : ℝ)
    (hbc : c ≤ b) (hC : 0 < C) (hBC : C ≤ B) :
    a * Real.log A + c * Real.log B + (b + d) * Real.log C ≤
      a * Real.log A + b * Real.log B + (c + d) * Real.log C := by
  sorry

end

section

variable {Ω L : Type*} [MeasurableSpace Ω] [Fintype L]
    {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem repaired_triple_error_bound (X : L → Ω → ℝ) (w : L → ℝ)
    (hi : iIndepFun X μ) (hm : ∀ l, AEMeasurable (X l) μ)
    (hb : ∀ l, ∀ᵐ ω ∂μ, X l ω ∈ Set.Icc (-1 : ℝ) 1)
    {G : ℝ} (hG : 0 ≤ G) (hmean : G ≤ ∑ l, w l * (∫ x, X l x ∂μ)) :
    μ.real {ω | (∑ l, w l * X l ω) ≤ 0} ≤
      Real.exp (-G^2 / (2 * ∑ l, w l^2)) := by
  sorry

end

section

variable {Ω L : Type*} [MeasurableSpace Ω] [Fintype L]
    {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem simultaneous_repaired_error_bound {J : Type*} [Fintype J]
    (X : J → L → Ω → ℝ) (w : J → L → ℝ) (G : J → ℝ)
    (hi : ∀ j, iIndepFun (X j) μ) (hm : ∀ j l, AEMeasurable (X j l) μ)
    (hb : ∀ j l, ∀ᵐ ω ∂μ, X j l ω ∈ Set.Icc (-1 : ℝ) 1)
    (hG : ∀ j, 0 ≤ G j) (hmean : ∀ j, G j ≤ ∑ l, w j l * (∫ x, X j l x ∂μ)) :
    μ.real {ω | ∃ j, (∑ l, w j l * X j l ω) ≤ 0} ≤
      ∑ j, Real.exp (-(G j)^2 / (2 * ∑ l, (w j l)^2)) := by
  sorry

end

section


theorem correlation_orbit_order {x y : ℝ} (hy : 0 < y) (hyx : y < x) (hx : x < 1) :
    0 < (1 - x) / 4 ∧ (1 - x) / 4 < (1 + x - 2 * y) / 4 ∧
      (1 + x - 2 * y) / 4 < (1 + x + 2 * y) / 4 ∧
      ∑ i, correlationOrbit x y i = 1 := by
  sorry

end

section


theorem orbit_recovery_from_correlations {A B C D x y : ℝ}
    (ht : A + B + C + D = 1)
    (hAB : A + B - C - D = x)
    (hAC : A - B + C - D = y)
    (hBC : A - B - C + D = y) :
    A = (1 + x + 2 * y) / 4 ∧ B = (1 + x - 2 * y) / 4 ∧
      C = (1 - x) / 4 ∧ D = (1 - x) / 4 := by
  sorry

end

section


theorem coalescent_correlation_domain {h t f : ℝ}
    (hh : 0 < h) (ht : 0 ≤ t) (hf : 0 < f) :
    0 < Real.exp (-h * (t + f)) / (1 + h) ∧
      Real.exp (-h * (t + f)) / (1 + h) < Real.exp (-h * t) / (1 + h) ∧
      Real.exp (-h * t) / (1 + h) < 1 := by
  sorry

end

section


theorem ordered_orbit_coordinates {A B C : ℝ}
    (hC : 0 ≤ C) (hBC : C ≤ B) (hAB : B ≤ A) (ht : A + B + 2 * C = 1) :
    0 ≤ A - B ∧ A - B ≤ 1 - 4 * C ∧ 1 - 4 * C ≤ 1 ∧
      correlationOrbit (1 - 4 * C) (A - B) = clockOrbit A B C := by
  sorry

end

section


theorem clock_pattern_orbits (a b : ℝ) :
    clockPattern a b false false false + clockPattern a b true true true =
      (1 + a ^ 2 + 2 * (a * b) ^ 2) / 4 ∧
    clockPattern a b false false true + clockPattern a b true true false =
      (1 + a ^ 2 - 2 * (a * b) ^ 2) / 4 ∧
    clockPattern a b false true false + clockPattern a b true false true =
      (1 - a ^ 2) / 4 ∧
    clockPattern a b false true true + clockPattern a b true false false =
      (1 - a ^ 2) / 4 := by
  sorry

end

section


theorem clock_cfn_realization {x y : ℝ} (hy : 0 < y) (hyx : y < x) (hx : x < 1) :
    ∃ a b : ℝ, 0 < a ∧ a < 1 ∧ 0 < b ∧ b < 1 ∧ a ^ 2 = x ∧ (a * b) ^ 2 = y := by
  sorry

end

section


theorem correlation_orbit_mixture {L : Type*} [Fintype L]
    (p : Weights L) (x y : L → ℝ) :
    (fun i => mean p (fun l => correlationOrbit (x l) (y l) i)) =
      correlationOrbit (mean p x) (mean p y) := by
  sorry

end

section


theorem mixture_is_strict_clock {L : Type*} [Fintype L]
    (p : Weights L) (x y : L → ℝ)
    (hy : ∀ l, 0 < y l) (hyx : ∀ l, y l < x l) (hx : ∀ l, x l < 1) :
    0 < mean p y ∧ mean p y < mean p x ∧ mean p x < 1 := by
  sorry

end

section


theorem finite_gibbs {I : Type*} [Fintype I] (p q : I → ℝ)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (hpt : ∑ i, p i = 1) (hqt : ∑ i, q i = 1) :
    finiteLogScore p q ≤ finiteLogScore p p := by
  sorry

end

section


theorem finite_gibbs_equality {I : Type*} [Fintype I] (p q : I → ℝ)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (hpt : ∑ i, p i = 1) (hqt : ∑ i, q i = 1) :
    finiteLogScore p q = finiteLogScore p p ↔ p = q := by
  sorry

end

section


theorem clock_fit_feasible {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (ht : a + b + c + d = 1) :
    (∀ i, 0 < clockFit a b c d i) ∧
    clockFit a b c d 2 ≤ clockFit a b c d 1 ∧
    clockFit a b c d 1 ≤ clockFit a b c d 0 ∧
    clockFit a b c d 0 + clockFit a b c d 1 + 2 * clockFit a b c d 2 = 1 := by
  sorry

end

section


theorem clock_fit_optimal {a b c d A B C : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (ht : a + b + c + d = 1)
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hBA : B ≤ A) (hCB : C ≤ B) (hQt : A + B + 2 * C = 1) :
    orbitLogScore a b c d A B C ≤ orbitLogScore a b c d
      (clockFit a b c d 0) (clockFit a b c d 1) (clockFit a b c d 2) := by
  sorry

end

section


theorem maximal_orbit_is_global_ml {a b c d A B C : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (ht : a + b + c + d = 1) (hbc : c ≤ b)
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hBA : B ≤ A) (hCB : C ≤ B) (hQt : A + B + 2 * C = 1) :
    orbitLogScore a c b d A B C ≤ orbitLogScore a b c d
      (clockFit a b c d 0) (clockFit a b c d 1) (clockFit a b c d 2) := by
  sorry

end

section


theorem wrong_topology_strictly_worse {a b c d A B C : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (ht : a + b + c + d = 1) (hbc : c < b) (hbd : d < b)
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hBC : C ≤ B) (hQt : A + B + 2 * C = 1) :
    orbitLogScore a c b d A B C < orbitLogScore a b c d a b ((c + d) / 2) := by
  sorry

end

section


theorem positive_ml_neighborhood {a b c d : ℝ}
    (hab : b < a) (hbc : c < b) (hbd : d < b) (hc : 0 < c) (hd : 0 < d) :
    0 < a ∧ 0 < b ∧ 0 < (c + d) / 2 ∧
      (c + d) / 2 < b ∧ b < a ∧ clockFit a b c d = clockOrbit a b ((c + d) / 2) := by
  sorry

end

section


theorem orbit_tests_positive_iff (a b c d : ℝ) :
    (∀ j, 0 < orbitTest a b c d j) ↔ MLGood a b c d := by
  sorry

end

section


theorem orbit_test_weighted_sum {L : Type*} [Fintype L]
    (w a b c d : L → ℝ) (j : Fin 5) :
    orbitTest (∑ l, w l * a l) (∑ l, w l * b l)
      (∑ l, w l * c l) (∑ l, w l * d l) j =
        ∑ l, w l * orbitTest (a l) (b l) (c l) (d l) j := by
  sorry

end

section


theorem simultaneous_ml_error_bound {Ω L J : Type*}
    [MeasurableSpace Ω] [Fintype L] [Fintype J]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (a b c d : J → L → Ω → ℝ) (w : L → ℝ) (gamma : ℝ)
    (hi : ∀ j k, iIndepFun (fun l ω => orbitTest (a j l ω) (b j l ω) (c j l ω) (d j l ω) k) μ)
    (hm : ∀ j k l, AEMeasurable (fun ω => orbitTest (a j l ω) (b j l ω) (c j l ω) (d j l ω) k) μ)
    (hb : ∀ j k l, ∀ᵐ ω ∂μ, orbitTest (a j l ω) (b j l ω) (c j l ω) (d j l ω) k ∈ Set.Icc (-1 : ℝ) 1)
    (hg : 0 ≤ gamma)
    (hmean : ∀ j k, gamma ≤ ∑ l, w l * (∫ ω, orbitTest (a j l ω) (b j l ω) (c j l ω) (d j l ω) k ∂μ)) :
    μ.real {ω | ∃ j, ¬ MLGood (∑ l, w l * a j l ω) (∑ l, w l * b j l ω)
      (∑ l, w l * c j l ω) (∑ l, w l * d j l ω)} ≤
        (5 * Fintype.card J : ℝ) * Real.exp (-gamma ^ 2 / (2 * ∑ l, w l ^ 2)) := by
  sorry

end

section


theorem equal_locus_squared_weights {m : ℕ} (hm : 0 < m) :
    (∑ _l : Fin m, ((1 : ℝ) / m) ^ 2) = 1 / m := by
  sorry

end

section


theorem equal_locus_exponent {m : ℕ} (hm : 0 < m) (gamma : ℝ) :
    -gamma ^ 2 / (2 * ∑ _l : Fin m, ((1 : ℝ) / m) ^ 2) =
      -(m : ℝ) * gamma ^ 2 / 2 := by
  sorry

end

end MultiplicityBalanceChallenge
