module

public import MissingGG.Main

@[expose] public section

namespace MissingGGChallenge
open MissingGG
open scoped BigOperators

variable {Ω Λ J A K : Type*}
  [Fintype Ω] [Fintype Λ] [Fintype J] [Fintype A] [Fintype K] [DecidableEq K]

theorem score_is_risk (P : Law Ω) (X : Ω → J → ℝ) (Q : Law Λ) (Y : Λ → J → ℝ)
    (c ε φ : ℝ) (hφ : 1 + φ ≠ 0) :
    score P X Q Y c ε φ =
      risk P X Q Y c ε φ (compromise (mean P X) (mean Q Y) φ) := by
  exact MissingGG.score_is_risk P X Q Y c ε φ hφ

theorem risk_gap (P : Law Ω) (X : Ω → J → ℝ) (Q : Law Λ) (Y : Λ → J → ℝ)
    (c ε φ : ℝ) (hφ : 1 + φ ≠ 0) (a : J → ℝ) :
    risk P X Q Y c ε φ a - score P X Q Y c ε φ =
      c * (1 + φ) * divergence
        (fun j => compromise (mean P X) (mean Q Y) φ j + ε)
        (fun j => a j + ε) := by
  exact MissingGG.risk_gap P X Q Y c ε φ hφ a

theorem score_minimizes (P : Law Ω) (X : Ω → J → ℝ) (Q : Law Λ) (Y : Λ → J → ℝ)
    (hX : ∀ ω j, 0 ≤ X ω j) (hY : ∀ η j, 0 ≤ Y η j)
    (c ε φ : ℝ) (hc : 0 < c) (hε : 0 ≤ ε) (hφ : 0 < φ)
    (a : J → ℝ)
    (ha : Admissible
      (fun j => compromise (mean P X) (mean Q Y) φ j + ε) (fun j => a j + ε))
    (hmass : ∑ j, a j = ∑ j, compromise (mean P X) (mean Q Y) φ j) :
    score P X Q Y c ε φ ≤ risk P X Q Y c ε φ a := by
  exact MissingGG.score_minimizes P X Q Y hX hY c ε φ hc hε hφ a ha hmass

theorem score_unique_minimizer
    (P : Law Ω) (X : Ω → J → ℝ) (Q : Law Λ) (Y : Λ → J → ℝ)
    (hX : ∀ ω j, 0 ≤ X ω j) (hY : ∀ η j, 0 ≤ Y η j)
    (c ε φ : ℝ) (hc : 0 < c) (hε : 0 ≤ ε) (hφ : 0 < φ)
    (a : J → ℝ)
    (ha : Admissible
      (fun j => compromise (mean P X) (mean Q Y) φ j + ε) (fun j => a j + ε))
    (hmass : ∑ j, a j = ∑ j, compromise (mean P X) (mean Q Y) φ j) :
    risk P X Q Y c ε φ a = score P X Q Y c ε φ ↔
      a = compromise (mean P X) (mean Q Y) φ := by
  exact MissingGG.score_unique_minimizer P X Q Y hX hY c ε φ hc hε hφ a ha hmass

theorem fractional_correction (P : Law Ω) (X : Ω → J → ℝ)
    (Q : Law Λ) (Y : Λ → J → ℝ) (c ε φ : ℝ) :
    score P X Q Y c ε φ = fractionalScore P X Q Y c ε φ + c * φ * jensenGap Q Y ε := by
  exact MissingGG.fractional_correction P X Q Y c ε φ

theorem fractional_exact_iff (P : Law Ω) (X : Ω → J → ℝ)
    (Q : Law Λ) (Y : Λ → J → ℝ) (hY : ∀ η j, 0 ≤ Y η j)
    (c ε φ : ℝ) (hc : 0 < c) (hε : 0 ≤ ε) (hφ : 0 < φ) :
    score P X Q Y c ε φ = fractionalScore P X Q Y c ε φ ↔ ConstantOnSupport Q Y := by
  exact MissingGG.fractional_exact_iff P X Q Y hY c ε φ hc hε hφ

theorem score_decomposition (P : Law Ω) (X : Ω → J → ℝ)
    (Q : Law Λ) (Y : Λ → J → ℝ) (c ε φ : ℝ) :
    score P X Q Y c ε φ = c * jensenGap P X ε + c * φ * jensenGap Q Y ε +
      c * (entropy ε (mean P X) + φ * entropy ε (mean Q Y) -
        (1 + φ) * entropy ε (compromise (mean P X) (mean Q Y) φ)) := by
  exact MissingGG.score_decomposition P X Q Y c ε φ

theorem mean_mismatch_nonneg (μ ν : J → ℝ)
    (hμ : ∀ j, 0 ≤ μ j) (hν : ∀ j, 0 ≤ ν j)
    (ε φ : ℝ) (hε : 0 ≤ ε) (hφ : 0 ≤ φ) :
    0 ≤ entropy ε μ + φ * entropy ε ν -
      (1+φ) * entropy ε (compromise μ ν φ) := by
  exact MissingGG.mean_mismatch_nonneg μ ν hμ hν ε φ hε hφ

theorem subset_zeta (w : A → ℝ) (b : A → Finset K) (S : Finset K) :
    subsetMass w b S = ∑ U ∈ S.powerset, exactMass w b U := by
  exact MissingGG.subset_zeta w b S

theorem presence_inversion (w : A → ℝ) (b : A → Finset K) (S : Finset K) :
    exactMass w b S = subsetMass w b S -
      ∑ U ∈ S.powerset.erase S, exactMass w b U := by
  exact MissingGG.presence_inversion w b S

theorem presence_total (w : A → ℝ) (b : A → Finset K) :
    (∑ S : Finset K, exactMass w b S) = ∑ x, w x := by
  exact MissingGG.presence_total w b

theorem conditional_presence_total (w : A → ℝ) (b : A → Finset K)
    (hz : ∑ x, w x ≠ 0) :
    (∑ S : Finset K, exactMass w b S / (∑ x, w x)) = 1 := by
  exact MissingGG.conditional_presence_total w b hz

theorem coeff_eq_enumeration (p : List ℝ) (k : ℕ) :
    coeff p k = ∑ w : Words p.length,
      wordWeight p w * (if wordCount w = k then 1 else 0) := by
  exact MissingGG.coeff_eq_enumeration p k

theorem count_expectation_exact (p : List ℝ) (f : ℕ → ℝ) :
    countExpectation p f =
      ∑ w : Words p.length, wordWeight p w * f (wordCount w) := by
  exact MissingGG.count_expectation_exact p f

theorem mixture_count_expectation {I : Type*} [Fintype I]
    (ρ : I → ℝ) (p : I → List ℝ) (f : ℕ → ℝ) :
    (∑ i, ρ i * countExpectation (p i) f) =
      ∑ i, ρ i * ∑ w : Words (p i).length, wordWeight (p i) w * f (wordCount w) := by
  exact MissingGG.mixture_count_expectation ρ p f

theorem posterior_average_is_not_product :
    ((1/2 : ℝ) * coeff [0,0] 1 + (1/2 : ℝ) * coeff [1,1] 1) = 0 ∧
      coeff [(1/2 : ℝ), (1/2 : ℝ)] 1 = 1/2 := by
  exact MissingGG.posterior_average_is_not_product

theorem masked_score_invariant {Ω Ω' Λ C J : Type*}
    [Fintype Ω] [Fintype Ω'] [Fintype Λ] [Fintype C] [Fintype J]
    [DecidableEq C]
    (P : Law Ω) (P' : Law Ω') (g : Ω → C) (g' : Ω' → C)
    (F : C → J → ℝ) (Q : Law Λ) (Y : Λ → J → ℝ)
    (c ε φ : ℝ)
    (hp : ∀ z, (∑ ω, if g ω = z then P.weight ω else 0) =
      ∑ ω, if g' ω = z then P'.weight ω else 0) :
    score P (fun ω => F (g ω)) Q Y c ε φ =
      score P' (fun ω => F (g' ω)) Q Y c ε φ := by
  exact MissingGG.masked_score_invariant P P' g g' F Q Y c ε φ hp

theorem deterministic_score_zero {Ω Λ J : Type*}
    [Fintype Ω] [Fintype Λ] [Fintype J]
    (P : Law Ω) (Q : Law Λ) (y : J → ℝ) (c ε φ : ℝ)
    (hφ : 1+φ ≠ 0) :
    score P (fun _ => y) Q (fun _ => y) c ε φ = 0 := by
  exact MissingGG.deterministic_score_zero P Q y c ε φ hφ

theorem jc_predictive_bins (r : ℝ) (j : Fin 15) :
    (∑ a : Fin 4, ∑ b : Fin 4, if jcBin a b = j then jcPair r a b else 0) =
      jcPredWeight ((1+3*r^2)/4) j := by
  exact MissingGG.jc_predictive_bins r j

theorem jc_completion_bins (r : ℝ) (j : Fin 15) :
    (∑ b : Fin 4, if jcBin 0 b = j then 4*jcPair r 0 b else 0) =
      jcCompWeight ((1+3*r^2)/4) j := by
  exact MissingGG.jc_completion_bins r j

theorem jc_observed_marginal (r : ℝ) (a : Fin 4) :
    (∑ b : Fin 4, jcPair r a b) = 1/4 := by
  exact MissingGG.jc_observed_marginal r a

theorem raw_ranking_reversal :
    jcFullScore (13/25) 2 0 + (1/10 : ℝ) <
      jcFullScore (103/400) 2 0 ∧
    jcFractionalScore (103/400) 2 0 + (1/5 : ℝ) <
      jcFractionalScore (13/25) 2 0 := by
  exact MissingGG.raw_ranking_reversal

theorem phycas_ranking_reversal :
    jcFullScore (13/25) 1 (1/15 : ℝ) + (3/50 : ℝ) <
      jcFullScore (103/400) 1 (1/15 : ℝ) ∧
    jcFractionalScore (103/400) 1 (1/15 : ℝ) + (3/50 : ℝ) <
      jcFractionalScore (13/25) 1 (1/15 : ℝ) := by
  exact MissingGG.phycas_ranking_reversal

end MissingGGChallenge
