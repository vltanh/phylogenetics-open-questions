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

end MultiplicityBalanceChallenge
