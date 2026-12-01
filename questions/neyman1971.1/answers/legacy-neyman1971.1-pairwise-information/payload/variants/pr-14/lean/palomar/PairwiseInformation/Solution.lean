import PairwiseInformation.Information

namespace PairwiseInformationChallenge
open PairwiseInformation

theorem sameSummary_iff (x y : Counts) : SameSummary x y ↔
    ∃ k : ℤ, (y.same : ℤ) = x.same + k ∧
      (y.one : ℤ) = x.one - k ∧ (y.two : ℤ) = x.two - k ∧
      (y.three : ℤ) = x.three - k ∧ (y.distinct : ℤ) = x.distinct + 2*k := by
  exact PairwiseInformation.sameSummary_iff x y

theorem mem_fibre (x y : Counts) : y ∈ fibre x ↔ SameSummary x y := by
  exact PairwiseInformation.mem_fibre x y

theorem fibre_card (x : Counts) :
    (fibre x).card = upperSlack x + lowerSlack x + 1 := by
  exact PairwiseInformation.fibre_card x

theorem fibre_card_le (x : Counts) : (fibre x).card ≤ x.total / 3 + 1 := by
  exact PairwiseInformation.fibre_card_le x

theorem fibre_card_sharp (n : ℕ) :
    ∃ x : Counts, x.total = n ∧ (fibre x).card = n / 3 + 1 := by
  exact PairwiseInformation.fibre_card_sharp n

theorem recover_with_one_count {x y : Counts} (h : SameSummary x y)
    (h0 : x.same = y.same) : x = y := by
  exact PairwiseInformation.recover_with_one_count h h0

theorem small_sample_injective {x y : Counts} (h : SameSummary x y)
    (hn : x.total < 3) : x = y := by
  exact PairwiseInformation.small_sample_injective h hn

theorem binary_counts_injective {x y : Counts} (h : SameSummary x y)
    (hx : x.distinct = 0) (hy : y.distinct = 0) : x = y := by
  exact PairwiseInformation.binary_counts_injective h hx hy

theorem pairwise_sufficient_iff {Θ : Type*} (n : ℕ) (hn : 3 ≤ n)
    (l : Θ → LogProfile) :
    PairwiseSufficient n l ↔ ∀ θ η, contrast (l θ) = contrast (l η) := by
  exact PairwiseInformation.pairwise_sufficient_iff n hn l

theorem small_sample_sufficient {Θ : Type*} (n : ℕ) (hn : n < 3)
    (l : Θ → LogProfile) : PairwiseSufficient n l := by
  exact PairwiseInformation.small_sample_sufficient n hn l

theorem pairwise_sufficient_iff_odds {Θ : Type*} (n : ℕ) (hn : 3 ≤ n)
    (p : Θ → Fin 5 → ℝ) (hp : ∀ θ i, 0 < p θ i) :
    PairwiseSufficient n (fun θ => logProfile (p θ)) ↔
      ∀ θ η, odds (p θ) = odds (p η) := by
  exact PairwiseInformation.pairwise_sufficient_iff_odds n hn p hp

theorem conditional_weight_formula (s : Finset Counts) (x y : Counts)
    (hy : SameSummary x y) (hs : ∀ z ∈ s, SameSummary x z) (l : LogProfile) :
    weight l y / (∑ z ∈ s, weight l z) =
      (coefficient y * Real.exp (((y.same : ℝ) - x.same) * contrast l)) /
      (∑ z ∈ s, coefficient z * Real.exp (((z.same : ℝ) - x.same) * contrast l)) := by
  exact PairwiseInformation.conditional_weight_formula s x y hy hs l

theorem conditional_fibre_formula (x y : Counts) (h : SameSummary x y) (l : LogProfile) :
    weight l y / (∑ z ∈ fibre x, weight l z) =
      conditional (fibre x) x (contrast l) y := by
  exact PairwiseInformation.conditional_fibre_formula x y h l

theorem conditional_KL_formula (s : Finset Counts) (hs : s.Nonempty)
    (x : Counts) (b g : ℝ) :
    conditionalKL s x b g =
      (b-g) * conditionalMean s x b + Real.log (partition s x g) -
        Real.log (partition s x b) := by
  exact PairwiseInformation.conditional_KL_formula s hs x b g

end PairwiseInformationChallenge
