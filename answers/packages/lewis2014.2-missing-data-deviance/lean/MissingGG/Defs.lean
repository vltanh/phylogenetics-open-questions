module

public import Mathlib

/-! Finite probability laws and the categorical deviance. Zero-count terms use
`Real.log 0 = 0`, hence `0 * log 0 = 0`. A reference is admissible only when
it is positive on every bin with positive combined expected count. -/

@[expose] public section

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
