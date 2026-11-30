import MultiplicityBalance.Concentration

set_option autoImplicit false

noncomputable section

namespace MultiplicityBalanceChallenge

open MultiplicityBalance MeasureTheory ProbabilityTheory Set
open scoped BigOperators

section

variable {L : Type*} [Fintype L]

theorem twice_imbalance (p q : Weights L) :
    2 * imbalance p q = ∑ l, |p.value l - q.value l| := by
  exact MultiplicityBalance.twice_imbalance p q

end

section

variable {L : Type*} [Fintype L]

theorem pooled_margin_bound (p q : Weights L) (u g : L → ℝ)
    (gamma D : ℝ) (hu : ∀ l, gamma ≤ u l ∧ u l ≤ D)
    (hg : ∀ l, gamma ≤ g l) :
    gamma - (D - gamma) * imbalance p q ≤ mean q u - mean p (fun l => u l - g l) := by
  exact MultiplicityBalance.pooled_margin_bound p q u g gamma D hu hg

end

section

variable {L : Type*} [Fintype L]

theorem sharp_margin (p q : Weights L) (gamma D : ℝ) :
    mean q (extremalLevel p q gamma D) -
      mean p (fun l => extremalLevel p q gamma D l - gamma) =
        gamma - (D - gamma) * imbalance p q := by
  exact MultiplicityBalance.sharp_margin p q gamma D

end

section

variable {L : Type*} [Fintype L]

theorem strict_robustness_iff (p q : Weights L) (gamma D : ℝ) (h : gamma ≤ D) :
    (∀ u g : L → ℝ, (∀ l, gamma ≤ u l ∧ u l ≤ D) →
      (∀ l, gamma ≤ g l ∧ g l ≤ u l) →
      mean p (fun l => u l - g l) < mean q u) ↔
    0 < gamma - (D - gamma) * imbalance p q := by
  exact MultiplicityBalance.strict_robustness_iff p q gamma D h

end

section


theorem msc_pair_integral {h : ℝ} (hh : 0 < h) (t : ℝ) :
    (∫ x : ℝ in Ioi 0,
      Real.exp (-x) * ((1 - Real.exp (-h * (t + x))) / 2)) =
      mscMismatch h t := by
  exact MultiplicityBalance.msc_pair_integral hh t

end

section

variable {L : Type*} [Fintype L]

theorem base_physical (b : Bool) :
    mscMismatch (rate b) (Real.log 2) = baseMismatch b := by
  exact MultiplicityBalance.base_physical b

end

section

variable {L : Type*} [Fintype L]

theorem cross_physical (b : Bool) (f : ℝ) :
    mscMismatch (rate b) (Real.log 2 + f) = crossMismatch b f := by
  exact MultiplicityBalance.cross_physical b f

end

section

variable {L : Type*} [Fintype L]

theorem chosen_reversal_bound (p q : Weights L) {f : ℝ} (hf : 0 ≤ f) :
    imbalance p q / 12 - f / 8 ≤
      mean p (fun l => baseMismatch (rateChoice p q l)) -
        mean q (fun l => crossMismatch (rateChoice p q l) f) := by
  exact MultiplicityBalance.chosen_reversal_bound p q hf

end

section

variable {L : Type*} [Fintype L]

theorem constructive_reversal (p q : Weights L) (h : p.value ≠ q.value) :
    0 < imbalance p q / 3 ∧
    imbalance p q / 24 ≤
      mean p (fun l => baseMismatch (rateChoice p q l)) -
        mean q (fun l => crossMismatch (rateChoice p q l) (imbalance p q / 3)) := by
  exact MultiplicityBalance.constructive_reversal p q h

end

section

variable {L : Type*} [Fintype L]

theorem universal_preservation_iff (p q : Weights L) :
    UniversallyPreserves p q ↔ p.value = q.value := by
  exact MultiplicityBalance.universal_preservation_iff p q

end

section

variable {L : Type*} [Fintype L]

theorem common_weight_repair (p : Weights L) (h : L → ℝ)
    (hh : ∀ l, 0 < h l) (t f : ℝ) (hf : 0 < f) :
    mean p (fun l => mscMismatch (h l) t) <
      mean p (fun l => mscMismatch (h l) (t + f)) := by
  exact MultiplicityBalance.common_weight_repair p h hh t f hf

end

section

variable {S L : Type*} [Fintype L] [Nonempty L]

theorem rank_one_iff_separable [Nonempty S] (counts : S → L → ℝ)
    (hc : ∀ a l, 0 < counts a l) :
    RankOneCounts counts ↔ SeparableCounts counts := by
  exact MultiplicityBalance.rank_one_iff_separable counts hc

end

section

variable {S L : Type*} [Fintype L] [Nonempty L]

theorem balance_characterization [Fintype S] [DecidableEq S] [Nonempty S]
    (hS : 3 ≤ Fintype.card S) (counts : S → L → ℝ) (lengths : L → ℝ)
    (hc : ∀ a l, 0 < counts a l) (hk : ∀ l, 0 < lengths l) :
    BalancedCounts counts lengths ↔ SeparableCounts counts := by
  exact MultiplicityBalance.balance_characterization hS counts lengths hc hk

end

section

variable {S L : Type*} [Fintype L] [Nonempty L]

theorem universal_count_characterization [Fintype S] [DecidableEq S] [Nonempty S]
    (hS : 3 ≤ Fintype.card S) (counts : S → L → ℝ) (lengths : L → ℝ)
    (hc : ∀ a l, 0 < counts a l) (hk : ∀ l, 0 < lengths l) :
    (∀ a b c, a ≠ b → a ≠ c → b ≠ c →
      UniversallyPreserves (pairWeights counts lengths hc hk a b)
        (pairWeights counts lengths hc hk a c)) ↔ SeparableCounts counts := by
  exact MultiplicityBalance.universal_count_characterization hS counts lengths hc hk

end

section


theorem all_individual_score_contraction
    {I J K A : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype A] [DecidableEq A]
    (x : I → A) (y : J → A) (z : K → A) (score : A → A → A → ℝ) :
    contractedScore x y z score = literalScore x y z score := by
  exact MultiplicityBalance.all_individual_score_contraction x y z score

end

section


theorem tensor_count_total
    {I J K A : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype A] [DecidableEq A]
    (x : I → A) (y : J → A) (z : K → A) :
    (∑ a, ∑ b, ∑ c, tensorCount x y z a b c) =
      (Fintype.card I : ℝ) * Fintype.card J * Fintype.card K := by
  exact MultiplicityBalance.tensor_count_total x y z

end

section


theorem weighted_locus_contraction {L A : Type*} [Fintype L] [Fintype A] [DecidableEq A]
    {I J K : L → Type*} [∀ l, Fintype (I l)] [∀ l, Fintype (J l)] [∀ l, Fintype (K l)]
    (x : ∀ l, I l → A) (y : ∀ l, J l → A) (z : ∀ l, K l → A)
    (weights : L → ℝ) (score : A → A → A → ℝ) :
    (∑ l, weights l * contractedScore (x l) (y l) (z l) score) =
      ∑ l, weights l * literalScore (x l) (y l) (z l) score := by
  exact MultiplicityBalance.weighted_locus_contraction x y z weights score

end

section


theorem tensor_multiplication_count {A : Type*} [Fintype A] :
    (∑ _a : A, ∑ _b : A, ∑ _c : A, (2 : ℕ)) = 2 * (Fintype.card A)^3 := by
  exact MultiplicityBalance.tensor_multiplication_count

end

section


theorem cfn_likelihood_contrast (a b c d A B C : ℝ) :
    (a * Real.log A + b * Real.log B + (c + d) * Real.log C) -
      (a * Real.log A + c * Real.log B + (b + d) * Real.log C) =
        (b - c) * (Real.log B - Real.log C) := by
  exact MultiplicityBalance.cfn_likelihood_contrast a b c d A B C

end

section


theorem cfn_likelihood_dominance (a b c d A B C : ℝ)
    (hbc : c ≤ b) (hC : 0 < C) (hBC : C ≤ B) :
    a * Real.log A + c * Real.log B + (b + d) * Real.log C ≤
      a * Real.log A + b * Real.log B + (c + d) * Real.log C := by
  exact MultiplicityBalance.cfn_likelihood_dominance a b c d A B C hbc hC hBC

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
  exact MultiplicityBalance.repaired_triple_error_bound X w hi hm hb hG hmean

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
  exact MultiplicityBalance.simultaneous_repaired_error_bound X w G hi hm hb hG hmean

end

end MultiplicityBalanceChallenge
