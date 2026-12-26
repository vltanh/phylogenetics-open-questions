import Mathlib

open scoped BigOperators
open Classical

namespace PsarWeightsChallenge
noncomputable section


/-- Inclusion mass of one alignment in a finite sample design. -/
def inclusion {Ω T : Type*} [Fintype T]
    (r : T → ℝ) (seen : T → Ω → Bool) (x : Ω) : ℝ :=
  ∑ t, if seen t x then r t else 0

/-- Score of the set of distinct observed alignments, with fixed state weights. -/
def linearScore {Ω T : Type*} [Fintype Ω]
    (seen : T → Ω → Bool) (w h : Ω → ℝ) (t : T) : ℝ :=
  ∑ x, if seen t x then w x * h x else 0

def expectedScore {Ω T : Type*} [Fintype Ω] [Fintype T]
    (r : T → ℝ) (seen : T → Ω → Bool) (w h : Ω → ℝ) : ℝ :=
  ∑ t, r t * linearScore seen w h t

/-- Product mass of finitely many independent, not necessarily identical draws. -/
def drawMass {D Ω : Type*} [Fintype D]
    (q : D → Ω → ℝ) (s : D → Ω) : ℝ := ∏ d, q d (s d)

/-- Whether a draw vector contains an alignment. -/
def hit {D Ω : Type*} [Fintype D] [DecidableEq Ω]
    (s : D → Ω) (x : Ω) : Bool := decide (∃ d, s d = x)

/-- Expected value of a support-only estimator after a nonzero number of Bernoulli draws.
The n=0 value is merely an algebraic extension. -/
def supportExpectation (n : ℕ) (p a b c : ℝ) : ℝ :=
  a * (1-p)^n + b * p^n + c * (1 - (1-p)^n - p^n)

def supportMean (n : ℕ) (p : ℝ) : ℝ := (1 + p^n - (1-p)^n) / 2

/-- Expected value of a support-only estimator after three Bernoulli draws.
The values a,b,c correspond to observed supports {0},{1},{0,1}. -/
def threeSupportExpectation (p a b c : ℝ) : ℝ :=
  a * (1 - p)^3 + b * p^3 + c * (1 - (1 - p)^3 - p^3)

/-- The distinct-support mean for two Bernoulli draws. -/
def twoSupportMean (p : ℝ) : ℝ := p^2 + (1 / 2) * (1 - (1-p)^2 - p^2)

/-- An endpoint-pair mixture: all contexts other than the two endpoints preserve the pair. -/
def pooledPair (a b r s : ℝ) : ℝ := 1 - a - b + a*r + b*s

def endpointPair (a b r s : ℝ) : ℝ := (a*r + b*s) / (a+b)

/-- A probability-weighted sample from its own law targets this two-state ratio. -/
def squaredPair (p : ℝ) : ℝ := p^2 / (p^2 + (1-p)^2)


theorem score_expectation {Ω T : Type*} [Fintype Ω] [Fintype T]
    (r : T → ℝ) (seen : T → Ω → Bool) (w h : Ω → ℝ) :
    expectedScore r seen w h =
      ∑ x, inclusion r seen x * (w x * h x) := by
  sorry

theorem unbiased_iff {Ω T : Type*} [Fintype Ω] [Fintype T] [DecidableEq Ω]
    (r : T → ℝ) (seen : T → Ω → Bool) (w p : Ω → ℝ) :
    (∀ h : Ω → ℝ, expectedScore r seen w h = ∑ x, p x * h x) ↔
      ∀ x, inclusion r seen x * w x = p x := by
  sorry

theorem ht_unbiased {Ω T : Type*} [Fintype Ω] [Fintype T]
    (r : T → ℝ) (seen : T → Ω → Bool) (p h : Ω → ℝ)
    (hcover : ∀ x, inclusion r seen x = 0 → p x = 0) :
    expectedScore r seen (fun x => p x / inclusion r seen x) h =
      ∑ x, p x * h x := by
  sorry

theorem missing_support_impossible {Ω T : Type*} [Fintype Ω] [Fintype T]
    [DecidableEq Ω] (r : T → ℝ) (seen : T → Ω → Bool) (p : Ω → ℝ)
    (x : Ω) (hx : inclusion r seen x = 0) (hp : p x ≠ 0) :
    ¬ ∃ w : Ω → ℝ, ∀ h : Ω → ℝ,
      expectedScore r seen w h = ∑ y, p y * h y := by
  sorry

theorem removed_atom_sum {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (q : Ω → ℝ) (x : Ω) (hq : ∑ y, q y = 1) :
    (∑ y, if y = x then 0 else q y) = 1 - q x := by
  sorry

theorem independent_inclusion {D Ω : Type*} [Fintype D] [Fintype Ω]
    [DecidableEq Ω] (q : D → Ω → ℝ)
    (hq : ∀ d, ∑ x, q d x = 1) (x : Ω) :
    inclusion (drawMass q) hit x = 1 - ∏ d, (1 - q d x) := by
  sorry

theorem distinct_three_bias :
    threeSupportExpectation (1/3) 0 1 (1/2) = 10/27 ∧
    threeSupportExpectation (1/3) 0 1 (1/2) ≠ (1/3 : ℝ) := by
  sorry

theorem no_universal_support_estimator (n : ℕ) (hn : 3 ≤ n) :
    ¬ ∃ a b c : ℝ, ∀ p : ℝ, 0 ≤ p → p ≤ 1 →
      supportExpectation n p a b c = p := by
  sorry

theorem two_draw_exact (p : ℝ) : twoSupportMean p = p := by
  sorry

theorem posterior_double_weighting : squaredPair (4/5) = 16/17 ∧
    squaredPair (4/5) ≠ (4/5 : ℝ) := by
  sorry

theorem ht_range_and_ratio_bias :
    ((3/4 : ℝ) / (1/4)) = 3 ∧
    (1/4 : ℝ) * 3 + (3/4) * 0 = 3/4 ∧
    (1/4 : ℝ) * 1 + (3/4) * 0 ≠ 3/4 := by
  sorry

theorem endpoint_decomposition (a b r s : ℝ) (hab : a+b ≠ 0) :
    pooledPair a b r s = 1 - (a+b) + (a+b) * endpointPair a b r s := by
  sorry

theorem pooled_bounds (a b r s : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    1-a-b ≤ pooledPair a b r s ∧ pooledPair a b r s ≤ 1 ∧
      pooledPair a b 0 0 = 1-a-b := by
  sorry

theorem endpoint_bounds (a b r s : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : 0 < a+b) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    0 ≤ endpointPair a b r s ∧ endpointPair a b r s ≤ 1 := by
  sorry

theorem pooled_hundred_witness :
    pooledPair (1/100) (1/100) 0 0 = 49/50 ∧
    endpointPair (1/100) (1/100) 0 0 = 0 := by
  sorry
end
end PsarWeightsChallenge
