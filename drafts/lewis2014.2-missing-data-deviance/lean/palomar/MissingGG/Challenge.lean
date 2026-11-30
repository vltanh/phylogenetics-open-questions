module

public import Mathlib

@[expose] public section

-- BEGIN SHARED DEFINITIONS
namespace MissingGG

open scoped BigOperators

structure Law (Ω : Type*) [Fintype Ω] where
  weight : Ω → ℝ
  nonneg : ∀ ω, 0 ≤ weight ω
  total : ∑ ω, weight ω = 1

noncomputable def Law.expect {Ω : Type*} [Fintype Ω]
    (P : Law Ω) (f : Ω → ℝ) : ℝ := ∑ ω, P.weight ω * f ω

noncomputable def h (x : ℝ) : ℝ := x * Real.log x

noncomputable def entropy {J : Type*} [Fintype J] (ε : ℝ) (x : J → ℝ) : ℝ :=
  ∑ j, h (x j + ε)

noncomputable def mean {Ω J : Type*} [Fintype Ω] [Fintype J]
    (P : Law Ω) (X : Ω → J → ℝ) (j : J) : ℝ := P.expect (fun ω => X ω j)

noncomputable def entropyMoment {Ω J : Type*} [Fintype Ω] [Fintype J]
    (P : Law Ω) (X : Ω → J → ℝ) (ε : ℝ) : ℝ :=
  P.expect (fun ω => entropy ε (X ω))

noncomputable def deviance {J : Type*} [Fintype J]
    (c ε : ℝ) (x a : J → ℝ) : ℝ :=
  c * (entropy ε x - ∑ j, (x j + ε) * Real.log (a j + ε))

noncomputable def expectedLoss {Ω J : Type*} [Fintype Ω] [Fintype J]
    (P : Law Ω) (X : Ω → J → ℝ) (c ε : ℝ) (a : J → ℝ) : ℝ :=
  P.expect (fun ω => deviance c ε (X ω) a)

noncomputable def risk {Ω Λ J : Type*} [Fintype Ω] [Fintype Λ] [Fintype J]
    (P : Law Ω) (X : Ω → J → ℝ) (Q : Law Λ) (Y : Λ → J → ℝ)
    (c ε φ : ℝ) (a : J → ℝ) : ℝ :=
  expectedLoss P X c ε a + φ * expectedLoss Q Y c ε a

noncomputable def compromise {J : Type*} (μ ν : J → ℝ) (φ : ℝ) (j : J) : ℝ :=
  (μ j + φ * ν j) / (1 + φ)

noncomputable def score {Ω Λ J : Type*} [Fintype Ω] [Fintype Λ] [Fintype J]
    (P : Law Ω) (X : Ω → J → ℝ) (Q : Law Λ) (Y : Λ → J → ℝ)
    (c ε φ : ℝ) : ℝ :=
  c * (entropyMoment P X ε + φ * entropyMoment Q Y ε -
    (1 + φ) * entropy ε (compromise (mean P X) (mean Q Y) φ))

noncomputable def jensenGap {Ω J : Type*} [Fintype Ω] [Fintype J]
    (P : Law Ω) (X : Ω → J → ℝ) (ε : ℝ) : ℝ :=
  entropyMoment P X ε - entropy ε (mean P X)

noncomputable def fractionalScore {Ω Λ J : Type*}
    [Fintype Ω] [Fintype Λ] [Fintype J]
    (P : Law Ω) (X : Ω → J → ℝ) (Q : Law Λ) (Y : Λ → J → ℝ)
    (c ε φ : ℝ) : ℝ :=
  c * (entropyMoment P X ε + φ * entropy ε (mean Q Y) -
    (1 + φ) * entropy ε (compromise (mean P X) (mean Q Y) φ))

noncomputable def divergence {J : Type*} [Fintype J] (u v : J → ℝ) : ℝ :=
  ∑ j, (h (u j) - u j * Real.log (v j))

def Admissible {J : Type*} (u a : J → ℝ) : Prop :=
  (∀ j, 0 ≤ a j) ∧ ∀ j, 0 < u j → 0 < a j

def ConstantOnSupport {Ω J : Type*} [Fintype Ω]
    (P : Law Ω) (X : Ω → J → ℝ) : Prop :=
  ∀ ω η, P.weight ω ≠ 0 → P.weight η ≠ 0 → X ω = X η

/-- Successive Bernoulli choices; the explicit outcome space is exponential. -/
def Words : ℕ → Type
  | 0 => Unit
  | n + 1 => Bool × Words n

instance wordsFintype : (n : ℕ) → Fintype (Words n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n + 1 =>
      letI : Fintype (Words n) := wordsFintype n
      inferInstanceAs (Fintype (Bool × Words n))

def wordCount : {n : ℕ} → Words n → ℕ
  | 0, _ => 0
  | _ + 1, (b, w) => (if b then 1 else 0) + wordCount w

noncomputable def wordWeight : (p : List ℝ) → Words p.length → ℝ
  | [], _ => 1
  | x :: xs, (b, w) => (if b then x else 1 - x) * wordWeight xs w

/-- Dynamic program for the Poisson--binomial count coefficients. -/
noncomputable def coeff : List ℝ → ℕ → ℝ
  | [], k => if k = 0 then 1 else 0
  | p :: ps, 0 => (1 - p) * coeff ps 0
  | p :: ps, k + 1 => (1 - p) * coeff ps (k + 1) + p * coeff ps k

noncomputable def countExpectation (p : List ℝ) (f : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.range (p.length + 1), coeff p k * f k

noncomputable def subsetMass {A : Type*} [Fintype A]
    {K : Type*} [Fintype K] [DecidableEq K]
    (w : A → ℝ) (b : A → Finset K) (S : Finset K) : ℝ :=
  ∑ x, if b x ⊆ S then w x else 0

noncomputable def exactMass {A : Type*} [Fintype A]
    {K : Type*} [Fintype K] [DecidableEq K]
    (w : A → ℝ) (b : A → Finset K) (S : Finset K) : ℝ :=
  ∑ x, if b x = S then w x else 0

noncomputable def logApprox (r : ℝ) (n : ℕ) : ℝ :=
  2 * ∑ i ∈ Finset.range n, ((r-1)/(r+1))^(2*i+1) / (2*(i : ℝ)+1)

noncomputable def logError (r : ℝ) (n : ℕ) : ℝ :=
  2 * |(r-1)/(r+1)|^(2*n+1) / (1-((r-1)/(r+1))^2)

noncomputable def jcTransition (r : ℝ) (a b : Fin 4) : ℝ :=
  r * (if a = b then 1 else 0) + (1-r)/4

noncomputable def jcPair (r : ℝ) (a b : Fin 4) : ℝ :=
  ∑ k : Fin 4, (1/4) * jcTransition r k a * jcTransition r k b

/-- Singletons A,C,G,T; pairs AC,AG,AT,CG,CT,GT; five unused bins. -/
def jcBin (a b : Fin 4) : Fin 15 :=
  ![![0,4,5,6], ![4,1,7,8], ![5,7,2,9], ![6,8,9,3]] a b

noncomputable def jcPredWeight (d : ℝ) (j : Fin 15) : ℝ :=
  if j.val < 4 then d/4 else if j.val < 10 then (1-d)/6 else 0

noncomputable def jcCompWeight (d : ℝ) (j : Fin 15) : ℝ :=
  if j.val = 0 then d else if 4 ≤ j.val ∧ j.val < 7 then (1-d)/3 else 0

noncomputable def jcActionWeight (d : ℝ) (j : Fin 15) : ℝ :=
  if j.val = 0 then 5*d/8 else if j.val < 4 then d/8 else
    if j.val < 7 then (1-d)/4 else if j.val < 10 then (1-d)/12 else 0

def oneHot (i : Fin 15) (j : Fin 15) : ℝ := if i = j then 1 else 0

noncomputable def oneHotEntropy (ε : ℝ) : ℝ := h (1+ε) + 14*h ε

noncomputable def jcActionEntropy (d ε : ℝ) : ℝ :=
  h (5*d/8+ε) + 3*h (d/8+ε) + 3*h ((1-d)/4+ε) + 3*h ((1-d)/12+ε) + 5*h ε

noncomputable def jcCompletionEntropy (d ε : ℝ) : ℝ :=
  h (d+ε) + 3*h ((1-d)/3+ε) + 11*h ε

noncomputable def jcFullScore (d c ε : ℝ) : ℝ :=
  c * (2*oneHotEntropy ε - 2*jcActionEntropy d ε)

noncomputable def jcFractionalScore (d c ε : ℝ) : ℝ :=
  c * (oneHotEntropy ε + jcCompletionEntropy d ε - 2*jcActionEntropy d ε)

end MissingGG
-- END SHARED DEFINITIONS

namespace MissingGGChallenge
open MissingGG
open scoped BigOperators

variable {Ω Λ J A K : Type*}
  [Fintype Ω] [Fintype Λ] [Fintype J] [Fintype A] [Fintype K] [DecidableEq K]

theorem score_is_risk (P : Law Ω) (X : Ω → J → ℝ) (Q : Law Λ) (Y : Λ → J → ℝ)
    (c ε φ : ℝ) (hφ : 1 + φ ≠ 0) :
    score P X Q Y c ε φ =
      risk P X Q Y c ε φ (compromise (mean P X) (mean Q Y) φ) := by
  sorry

theorem risk_gap (P : Law Ω) (X : Ω → J → ℝ) (Q : Law Λ) (Y : Λ → J → ℝ)
    (c ε φ : ℝ) (hφ : 1 + φ ≠ 0) (a : J → ℝ) :
    risk P X Q Y c ε φ a - score P X Q Y c ε φ =
      c * (1 + φ) * divergence
        (fun j => compromise (mean P X) (mean Q Y) φ j + ε)
        (fun j => a j + ε) := by
  sorry

theorem score_minimizes (P : Law Ω) (X : Ω → J → ℝ) (Q : Law Λ) (Y : Λ → J → ℝ)
    (hX : ∀ ω j, 0 ≤ X ω j) (hY : ∀ η j, 0 ≤ Y η j)
    (c ε φ : ℝ) (hc : 0 < c) (hε : 0 ≤ ε) (hφ : 0 < φ)
    (a : J → ℝ)
    (ha : Admissible
      (fun j => compromise (mean P X) (mean Q Y) φ j + ε) (fun j => a j + ε))
    (hmass : ∑ j, a j = ∑ j, compromise (mean P X) (mean Q Y) φ j) :
    score P X Q Y c ε φ ≤ risk P X Q Y c ε φ a := by
  sorry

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
  sorry

theorem fractional_correction (P : Law Ω) (X : Ω → J → ℝ)
    (Q : Law Λ) (Y : Λ → J → ℝ) (c ε φ : ℝ) :
    score P X Q Y c ε φ = fractionalScore P X Q Y c ε φ + c * φ * jensenGap Q Y ε := by
  sorry

theorem fractional_exact_iff (P : Law Ω) (X : Ω → J → ℝ)
    (Q : Law Λ) (Y : Λ → J → ℝ) (hY : ∀ η j, 0 ≤ Y η j)
    (c ε φ : ℝ) (hc : 0 < c) (hε : 0 ≤ ε) (hφ : 0 < φ) :
    score P X Q Y c ε φ = fractionalScore P X Q Y c ε φ ↔ ConstantOnSupport Q Y := by
  sorry

theorem score_decomposition (P : Law Ω) (X : Ω → J → ℝ)
    (Q : Law Λ) (Y : Λ → J → ℝ) (c ε φ : ℝ) :
    score P X Q Y c ε φ = c * jensenGap P X ε + c * φ * jensenGap Q Y ε +
      c * (entropy ε (mean P X) + φ * entropy ε (mean Q Y) -
        (1 + φ) * entropy ε (compromise (mean P X) (mean Q Y) φ)) := by
  sorry

theorem mean_mismatch_nonneg (μ ν : J → ℝ)
    (hμ : ∀ j, 0 ≤ μ j) (hν : ∀ j, 0 ≤ ν j)
    (ε φ : ℝ) (hε : 0 ≤ ε) (hφ : 0 ≤ φ) :
    0 ≤ entropy ε μ + φ * entropy ε ν -
      (1+φ) * entropy ε (compromise μ ν φ) := by
  sorry

theorem subset_zeta (w : A → ℝ) (b : A → Finset K) (S : Finset K) :
    subsetMass w b S = ∑ U ∈ S.powerset, exactMass w b U := by
  sorry

theorem presence_inversion (w : A → ℝ) (b : A → Finset K) (S : Finset K) :
    exactMass w b S = subsetMass w b S -
      ∑ U ∈ S.powerset.erase S, exactMass w b U := by
  sorry

theorem presence_total (w : A → ℝ) (b : A → Finset K) :
    (∑ S : Finset K, exactMass w b S) = ∑ x, w x := by
  sorry

theorem conditional_presence_total (w : A → ℝ) (b : A → Finset K)
    (hz : ∑ x, w x ≠ 0) :
    (∑ S : Finset K, exactMass w b S / (∑ x, w x)) = 1 := by
  sorry

theorem coeff_eq_enumeration (p : List ℝ) (k : ℕ) :
    coeff p k = ∑ w : Words p.length,
      wordWeight p w * (if wordCount w = k then 1 else 0) := by
  sorry

theorem count_expectation_exact (p : List ℝ) (f : ℕ → ℝ) :
    countExpectation p f =
      ∑ w : Words p.length, wordWeight p w * f (wordCount w) := by
  sorry

theorem mixture_count_expectation {I : Type*} [Fintype I]
    (ρ : I → ℝ) (p : I → List ℝ) (f : ℕ → ℝ) :
    (∑ i, ρ i * countExpectation (p i) f) =
      ∑ i, ρ i * ∑ w : Words (p i).length, wordWeight (p i) w * f (wordCount w) := by
  sorry

theorem posterior_average_is_not_product :
    ((1/2 : ℝ) * coeff [0,0] 1 + (1/2 : ℝ) * coeff [1,1] 1) = 0 ∧
      coeff [(1/2 : ℝ), (1/2 : ℝ)] 1 = 1/2 := by
  sorry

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
  sorry

theorem deterministic_score_zero {Ω Λ J : Type*}
    [Fintype Ω] [Fintype Λ] [Fintype J]
    (P : Law Ω) (Q : Law Λ) (y : J → ℝ) (c ε φ : ℝ)
    (hφ : 1+φ ≠ 0) :
    score P (fun _ => y) Q (fun _ => y) c ε φ = 0 := by
  sorry

theorem jc_predictive_bins (r : ℝ) (j : Fin 15) :
    (∑ a : Fin 4, ∑ b : Fin 4, if jcBin a b = j then jcPair r a b else 0) =
      jcPredWeight ((1+3*r^2)/4) j := by
  sorry

theorem jc_completion_bins (r : ℝ) (j : Fin 15) :
    (∑ b : Fin 4, if jcBin 0 b = j then 4*jcPair r 0 b else 0) =
      jcCompWeight ((1+3*r^2)/4) j := by
  sorry

theorem jc_observed_marginal (r : ℝ) (a : Fin 4) :
    (∑ b : Fin 4, jcPair r a b) = 1/4 := by
  sorry

theorem raw_ranking_reversal :
    jcFullScore (13/25) 2 0 + (1/10 : ℝ) <
      jcFullScore (103/400) 2 0 ∧
    jcFractionalScore (103/400) 2 0 + (1/5 : ℝ) <
      jcFractionalScore (13/25) 2 0 := by
  sorry

theorem phycas_ranking_reversal :
    jcFullScore (13/25) 1 (1/15 : ℝ) + (3/50 : ℝ) <
      jcFullScore (103/400) 1 (1/15 : ℝ) ∧
    jcFractionalScore (103/400) 1 (1/15 : ℝ) + (3/50 : ℝ) <
      jcFractionalScore (13/25) 1 (1/15 : ℝ) := by
  sorry

end MissingGGChallenge
