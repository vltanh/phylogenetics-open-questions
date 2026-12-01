import Mathlib

/-! Independent source challenge. It imports no proof-library module.
The shared blocks contain exact mathematical definitions and elementary proofs
that the explicitly defined laws are nonnegative and normalized. None assumes
an estimator, moment, covariance, risk, or reconstruction conclusion.

The deliberate target placeholders belong only to this challenge. The matching
Solution and proof modules supply proof source without placeholders. -/

noncomputable section
open Filter
open scoped Topology BigOperators symmDiff

-- BEGIN SHARED DEFINITIONS
namespace DivergingKmers

structure FiniteLaw (Ω : Type*) [Fintype Ω] where
  weight : Ω → ℝ
  nonnegative : ∀ ω, 0 ≤ weight ω
  normalized : ∑ ω, weight ω = 1

def expect {Ω : Type*} [Fintype Ω] (P : FiniteLaw Ω) (f : Ω → ℝ) : ℝ :=
  ∑ ω, P.weight ω * f ω

def eventMass {Ω : Type*} [Fintype Ω] (P : FiniteLaw Ω) (E : Ω → Prop) : ℝ :=
  by classical exact ∑ ω, if E ω then P.weight ω else 0

def variance {Ω : Type*} [Fintype Ω] (P : FiniteLaw Ω) (f : Ω → ℝ) : ℝ :=
  expect P (fun ω => (f ω - expect P f) ^ 2)

def sign (b : Bool) : ℝ := if b then -1 else 1

def siteWeight (ρ : ℝ) (z : Bool × Bool) : ℝ :=
  (1 + ρ * sign z.1 * sign z.2) / 4

def iidWeight {I : Type*} [Fintype I] (ρ : ℝ) (z : I → Bool × Bool) : ℝ :=
  ∏ i, siteWeight ρ (z i)

def character {I : Type*} [DecidableEq I] (F : Finset I) (x : I → Bool) : ℝ :=
  ∏ i ∈ F, sign (x i)

def edge (i r : ℕ) : Finset ℕ := {i, i+r}

abbrev touches (i r p s : ℕ) : Prop :=
  i = p ∨ i = p+s ∨ i+r = p ∨ i+r = p+s

abbrev edgeMatch (i r p s j u : ℕ) : Prop :=
  edge i r ∆ edge p s = edge j r ∆ edge u s

def moment (ρ : ℝ) (F G : Finset ℕ) : ℝ :=
  if F = G then ρ ^ F.card else 0

def fourthMoment (ρ : ℝ) (i r p s j u : ℕ) : ℝ :=
  moment ρ (edge i r ∆ edge p s) (edge j r ∆ edge u s)

def fiber (L i r p s : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range L).product (Finset.range L)).filter
    (fun z => edgeMatch i r p s z.1 z.2)

def fiberMoment (ρ : ℝ) (L i r p s : ℕ) : ℝ :=
  ∑ j ∈ Finset.range L, ∑ u ∈ Finset.range L, fourthMoment ρ i r p s j u

def covariancePolynomial (ρ : ℝ) (L r s : ℕ) : ℝ :=
  ∑ i ∈ Finset.range L, ∑ p ∈ Finset.range L,
    (fiberMoment ρ L i r p s - ρ ^ 4)

def averagedVariancePolynomial (ρ : ℝ) (L R : ℕ) : ℝ :=
  (∑ r ∈ Finset.range R, ∑ s ∈ Finset.range R,
      covariancePolynomial ρ L (r+1) (s+1)) / ((R:ℝ) * L) ^ 2

def block (x : ℕ → Bool) (i k : ℕ) : Fin k → Bool := fun j => x (i+j)

def histogram {A : Type*} [Fintype A] [DecidableEq A]
    (v : ℕ → A) (L : ℕ) (a : A) : ℕ :=
  ((Finset.range L).filter (fun i => v i = a)).card

def spectrum (x : ℕ → Bool) (m k : ℕ) (w : Fin k → Bool) : ℕ :=
  histogram (fun i => block x i k) (m+1-k) w

def «prefix» {k : ℕ} (w : Fin (k+1) → Bool) : Fin k → Bool :=
  fun j => w ⟨j, by omega⟩

def suffix {k : ℕ} (w : Fin (k+1) → Bool) : Fin k → Bool :=
  fun j => w ⟨j+1, by omega⟩

def flow {k : ℕ} (c : (Fin (k+1) → Bool) → ℕ) (v : Fin k → Bool) : ℤ :=
  ∑ w, (c w : ℤ) *
    ((if «prefix» w = v then 1 else 0) - (if suffix w = v then 1 else 0))

def lagSum (x : ℕ → Bool) (L r : ℕ) : ℝ :=
  ∑ i ∈ Finset.range L, sign (x i) * sign (x (i+r))

abbrev PeriodicWord (a h : ℕ) (x : Fin (a+h) → Bool) : Prop :=
  ∀ i : Fin h, x ⟨a+i, by omega⟩ = x ⟨i, by omega⟩

def riskBudget (n m k : ℕ) (ε : ℝ) : ℝ :=
  n / (2:ℝ)^(k-1) + (n.choose 2 : ℝ) *
    (3 / ((min (k-1) (m/2) : ℕ) : ℝ) +
      4 / ((m-min (k-1) (m/2) : ℕ) : ℝ)) / ε^2

end DivergingKmers
-- END SHARED DEFINITIONS

namespace DivergingKmers

-- BEGIN SHARED site_nonnegative
theorem site_nonnegative (ρ : ℝ) (hρ0 : -1 ≤ ρ) (hρ1 : ρ ≤ 1)
    (z : Bool × Bool) : 0 ≤ siteWeight ρ z := by
  rcases z with ⟨x,y⟩
  cases x <;> cases y <;> simp [siteWeight,sign] <;> linarith
-- END SHARED site_nonnegative

-- BEGIN SHARED site_normalized
theorem site_normalized (ρ : ℝ) : ∑ z : Bool × Bool, siteWeight ρ z = 1 := by
  simp [Fintype.sum_prod_type, Fintype.sum_bool, siteWeight, sign]
  ring
-- END SHARED site_normalized

-- BEGIN SHARED pairIID
def pairIID {I : Type*} [Fintype I] [DecidableEq I]
    (ρ : ℝ) (hρ0 : -1 ≤ ρ) (hρ1 : ρ ≤ 1) : FiniteLaw (I → Bool × Bool) where
  weight := iidWeight ρ
  nonnegative := fun z => Finset.prod_nonneg (fun i _ => site_nonnegative ρ hρ0 hρ1 (z i))
  normalized := by
    unfold iidWeight
    rw [← Fintype.prod_sum]
    simp [site_normalized]
-- END SHARED pairIID

-- BEGIN SHARED recoveredLagFeature
def recoveredLagFeature {h : ℕ} (c : (Fin (h + 1) → Bool) → ℕ)
    (t : Fin h → Bool) (R r : ℕ) (hR : R ≤ h) (hr : r ≤ R) : ℝ :=
  (∑ w : Fin (h + 1) → Bool,
    (c w : ℝ) * sign (w ⟨0, by omega⟩) * sign (w ⟨r, by omega⟩)) +
  ∑ j : Fin (h - R),
    sign (t ⟨j, by omega⟩) * sign (t ⟨j + r, by omega⟩)
-- END SHARED recoveredLagFeature

-- BEGIN SHARED uniformWordWeight_nonnegative
theorem uniformWordWeight_nonnegative (n : ℕ) : 0 ≤ 1 / (2 : ℝ) ^ n := by
  positivity
-- END SHARED uniformWordWeight_nonnegative

-- BEGIN SHARED uniformWordWeight_normalized
theorem uniformWordWeight_normalized (n : ℕ) :
    (∑ _ : Fin n → Bool, 1 / (2 : ℝ) ^ n) = 1 := by
  have hp : (2 : ℝ) ^ n ≠ 0 := by positivity
  simp [hp]
-- END SHARED uniformWordWeight_normalized

-- BEGIN SHARED uniformWordLaw
def uniformWordLaw (n : ℕ) : FiniteLaw (Fin n → Bool) where
  weight := fun _ => 1 / ((2 : ℕ) : ℝ) ^ n
  nonnegative := fun _ => uniformWordWeight_nonnegative n
  normalized := uniformWordWeight_normalized n
-- END SHARED uniformWordLaw

-- BEGIN SHARED finiteEdge
def finiteEdge {L R : ℕ} (i : Fin L) (r : Fin R) : Finset (Fin (L + R)) :=
  {⟨i.val, by omega⟩, ⟨i.val + (r.val + 1), by omega⟩}
-- END SHARED finiteEdge

-- BEGIN SHARED finiteLag
def finiteLag {L R : ℕ} (x : Fin (L + R) → Bool) (r : Fin R) : ℝ :=
  ∑ i : Fin L, character (finiteEdge i r) x
-- END SHARED finiteLag

-- BEGIN SHARED lagProduct
def lagProduct {L R : ℕ} (r : Fin R) (z : Fin (L + R) → Bool × Bool) : ℝ :=
  finiteLag (fun i => (z i).1) r * finiteLag (fun i => (z i).2) r
-- END SHARED lagProduct

-- BEGIN SHARED actualAverage
def actualAverage {L R : ℕ} (z : Fin (L + R) → Bool × Bool) : ℝ :=
  (∑ r : Fin R, lagProduct r z) / ((R : ℝ) * L)
-- END SHARED actualAverage

-- BEGIN SHARED extendSample
def extendSample {N : ℕ} (x : Fin N → Bool) (i : ℕ) : Bool :=
  if h : i < N then x ⟨i, h⟩ else false
-- END SHARED extendSample

-- BEGIN SHARED boundaryCollision
def boundaryCollision {m : ℕ} (x : Fin m → Bool) (h : ℕ) : Prop :=
  block (extendSample x) 0 h = block (extendSample x) (m - h) h
-- END SHARED boundaryCollision

-- BEGIN SHARED wordSpectrum
def wordSpectrum {m : ℕ} (x : Fin m → Bool) (h : ℕ) :
    (Fin (h + 1) → Bool) → ℕ := spectrum (extendSample x) m (h + 1)
-- END SHARED wordSpectrum

-- BEGIN SHARED decodedLagFeature
def decodedLagFeature {h R : ℕ} (hR : R ≤ h)
    (c : (Fin (h + 1) → Bool) → ℕ) (r : Fin R) : ℝ :=
  if ht : ∃ t : Fin h → Bool, flow c t = -1 then
    recoveredLagFeature c (Classical.choose ht) R (r.val + 1) hR (by omega)
  else 0
-- END SHARED decodedLagFeature

-- BEGIN SHARED decodedAverage
def decodedAverage {L R h : ℕ} (hR : R ≤ h)
    (c d : (Fin (h + 1) → Bool) → ℕ) : ℝ :=
  (∑ r : Fin R, decodedLagFeature hR c r * decodedLagFeature hR d r) /
    ((R : ℝ) * L)
-- END SHARED decodedAverage

-- BEGIN SHARED decodedPair
def decodedPair {L R h : ℕ} (hR : R ≤ h)
    (z : Fin (L + R) → Bool × Bool) : ℝ :=
  decodedAverage (L := L) hR
    (wordSpectrum (fun i => (z i).1) h)
    (wordSpectrum (fun i => (z i).2) h)
-- END SHARED decodedPair

-- BEGIN SHARED pushLaw
def pushLaw {Ω A : Type*} [Fintype Ω] [Fintype A]
    (Q : FiniteLaw Ω) (f : Ω → A) : FiniteLaw A := by
  classical
  refine {
    weight := fun a => ∑ ω, if f ω = a then Q.weight ω else 0
    nonnegative := ?_
    normalized := ?_
  }
  · intro a
    apply Finset.sum_nonneg
    intro ω _
    split_ifs <;> first | exact Q.nonnegative ω | rfl
  · rw [Finset.sum_comm]
    simp [Q.normalized]
-- END SHARED pushLaw

-- BEGIN SHARED jointPair
def jointPair {Ω V P : Type*} {L R : ℕ}
    (sample : V → Ω → Fin (L + R) → Bool) (left right : P → V)
    (p : P) (ω : Ω) : Fin (L + R) → Bool × Bool :=
  fun i => (sample (left p) ω i, sample (right p) ω i)
-- END SHARED jointPair

-- BEGIN SHARED familyFailure
def familyFailure {Ω V P : Type*} {L R h : ℕ}
    (sample : V → Ω → Fin (L + R) → Bool) (left right : P → V)
    (ρ : P → ℝ) (hR : R ≤ h) (ε : ℝ) (ω : Ω) : Prop :=
  (∃ v, boundaryCollision (sample v ω) h) ∨
    ∃ p, ε ≤ |max 0 (min 1 (decodedPair hR (jointPair sample left right p ω))) - (ρ p)^2|
-- END SHARED familyFailure

-- BEGIN SHARED PairIndex
abbrev PairIndex (n : ℕ) := Σ j : Fin n, Fin j.val
-- END SHARED PairIndex

-- BEGIN SHARED lowerEndpoint
def lowerEndpoint {n : ℕ} (p : PairIndex n) : Fin n :=
  ⟨p.2.val, p.2.isLt.trans p.1.isLt⟩
-- END SHARED lowerEndpoint

-- BEGIN SHARED upperEndpoint
def upperEndpoint {n : ℕ} (p : PairIndex n) : Fin n := p.1
-- END SHARED upperEndpoint

-- BEGIN SHARED selectedR
def selectedR (m h : ℕ) : ℕ := min h (m / 2)
-- END SHARED selectedR

-- BEGIN SHARED selectedL
def selectedL (m h : ℕ) : ℕ := m - selectedR m h
-- END SHARED selectedL

end DivergingKmers

namespace DivergingKmersChallenge
open DivergingKmers

/-- Lemma 2, endpoint flow identity. -/
theorem spectrum_flow (x : ℕ → Bool) (m h : ℕ) (v : Fin h → Bool) :
    flow (spectrum x m (h + 1)) v =
      (if block x 0 h = v then 1 else 0) -
      (if block x (m - h) h = v then 1 else 0) := by
  sorry

/-- Lemma 2, exact suffix correction. -/
theorem recovered_feature_eq (x : ℕ → Bool) (m h R r : ℕ)
    (hm : h < m) (hR : R ≤ h) (hr : r ≤ R) (t : Fin h → Bool)
    (ht : flow (spectrum x m (h + 1)) t = -1) :
    recoveredLagFeature (spectrum x m (h + 1)) t R r hR hr =
      lagSum x (m - R) r := by
  sorry

/-- Lemma 2, exact overlapping-boundary collision mass. -/
theorem uniform_periodic_mass {a h : ℕ} (ha : 0 < a) :
    eventMass (uniformWordLaw (a + h)) (PeriodicWord a h) = 1 / (2 : ℝ) ^ h := by
  sorry

/-- Section 3, Walsh-character moment from the actual iid law. -/
theorem iid_character_moment {I : Type*} [Fintype I] [DecidableEq I]
    (ρ : ℝ) (hρ0 : -1 ≤ ρ) (hρ1 : ρ ≤ 1) (F G : Finset I) :
    expect (pairIID ρ hρ0 hρ1)
      (fun z => character F (fun i => (z i).1) * character G (fun i => (z i).2)) =
      if F = G then ρ ^ F.card else 0 := by
  sorry

/-- Lemma 3, equal-lag four-edge classification. -/
theorem edge_match_same (r i p j u : ℕ) (hr : 0 < r) :
    edgeMatch i r p r j u ↔
      (i = p ∧ j = u) ∨ (i = j ∧ p = u) ∨ (i = u ∧ p = j) := by
  sorry

/-- Lemma 3, unequal-lag four-edge classification. -/
theorem edge_match_distinct (r s i p j u : ℕ)
    (hr : 0 < r) (hs : 0 < s) (hrs : r ≠ s) :
    edgeMatch i r p s j u ↔
      (i = j ∧ p = u) ∨
      (i = p ∧ j = i+s ∧ u = i+r) ∨
      (p = i+r ∧ j = i+s ∧ u = i) ∨
      (i = p+s ∧ j = p ∧ u = p+r) ∨
      (i+r = p+s ∧ j+s = i ∧ u+r = p ∧ j = u) := by
  sorry

/-- Lemma 4, exact finite statistic mean. -/
theorem actual_mean (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (L R : ℕ) (hL : 0 < L) (hR : 0 < R) :
    expect (pairIID (I := Fin (L + R)) ρ (by linarith) hρ1)
      actualAverage = ρ^2 := by
  sorry

/-- Lemma 4, actual iid mean-square and polynomial identity. -/
theorem actual_mean_square_identity (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (L R : ℕ) (hL : 0 < L) (hR : 0 < R) :
    expect (pairIID (I := Fin (L + R)) ρ (by linarith) hρ1)
      (fun z => (actualAverage z - ρ^2)^2) = averagedVariancePolynomial ρ L R := by
  sorry

/-- Lemma 4, actual finite iid mean-square bound. -/
theorem actual_mean_square_bound (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (L R : ℕ) (hL : 0 < L) (hR : 0 < R) :
    expect (pairIID (I := Fin (L + R)) ρ (by linarith) hρ1)
      (fun z => (actualAverage z - ρ^2)^2) ≤ 3/(R : ℝ) + 4/(L : ℝ) := by
  sorry

/-- Theorem 1 proof, count-only pair estimator risk. -/
theorem decoded_pair_risk (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (L R h : ℕ) (hL : 0 < L) (hRpos : 0 < R) (hR : R ≤ h)
    (hm : h < L + R) (ε : ℝ) (hε : 0 < ε) :
    eventMass (pairIID (I := Fin (L + R)) ρ (by linarith) hρ1)
      (fun z =>
        (boundaryCollision (fun i => (z i).1) h ∨
          boundaryCollision (fun i => (z i).2) h) ∨
        ε ≤ |max 0 (min 1 (decodedPair hR z)) - ρ^2|) ≤
      2 / (2 : ℝ)^h + (3/(R : ℝ) + 4/(L : ℝ)) / ε^2 := by
  sorry

/-- Lemma 2, count-observable abstention exactly equals boundary collision. -/
theorem boundaryCollision_iff_no_negative_flow {m : ℕ} (x : Fin m → Bool) (h : ℕ) :
    boundaryCollision x h ↔ ¬∃ v : Fin h → Bool, flow (wordSpectrum x h) v = -1 := by
  sorry

/-- Theorem 1, admissibility of the explicit lag selectors. -/
theorem selected_parameters (m h : ℕ) (hm : 2 ≤ m) (hh : 1 ≤ h) (hsmall : h < m) :
    0 < selectedL m h ∧ 0 < selectedR m h ∧ selectedR m h ≤ h ∧
      selectedL m h + selectedR m h = m ∧ h < selectedL m h + selectedR m h := by
  sorry

/-- Theorem 1, complete simultaneous count-only bound with min 1. -/
theorem simultaneous_nleaf_risk_clipped {Ω : Type*} [Fintype Ω]
    (n L R h : ℕ) (hL : 0 < L) (hRpos : 0 < R) (hR : R ≤ h) (hm : h < L + R)
    (Q : FiniteLaw Ω) (sample : Fin n → Ω → Fin (L + R) → Bool)
    (ρ : PairIndex n → ℝ) (hρ0 : ∀ p, 0 ≤ ρ p) (hρ1 : ∀ p, ρ p ≤ 1)
    (hleaf : ∀ v, pushLaw Q (sample v) = uniformWordLaw (L + R))
    (hpair : ∀ p, pushLaw Q (jointPair sample lowerEndpoint upperEndpoint p) =
      pairIID (I := Fin (L + R)) (ρ p) (by linarith [hρ0 p]) (hρ1 p))
    (ε : ℝ) (hε : 0 < ε) :
    eventMass Q (familyFailure sample lowerEndpoint upperEndpoint ρ hR ε) ≤
      min 1 ((n : ℝ) / (2 : ℝ)^h +
        (n.choose 2 : ℝ) * (3/(R : ℝ) + 4/(L : ℝ)) / ε^2) := by
  sorry

/-- Corollary 5, exact displayed budget vanishes for arbitrary k divergence. -/
theorem riskBudget_tendsto_zero (n : ℕ) (ε : ℝ) (k : ℕ → ℕ)
    (hk : Tendsto k atTop atTop) :
    Tendsto (fun m => riskBudget n m (k m) ε) atTop (𝓝 0) := by
  sorry

/-- Corollary 5, actual simultaneous correlation consistency. -/
theorem simultaneous_consistency {Ω : ℕ → Type*} [∀ t, Fintype (Ω t)]
    (n : ℕ) (h R L : ℕ → ℕ)
    (hh : Tendsto h atTop atTop) (hRt : Tendsto R atTop atTop)
    (hLt : Tendsto L atTop atTop)
    (hL : ∀ t, 0 < L t) (hRpos : ∀ t, 0 < R t)
    (hR : ∀ t, R t ≤ h t) (hm : ∀ t, h t < L t + R t)
    (Q : ∀ t, FiniteLaw (Ω t))
    (sample : ∀ t, Fin n → Ω t → Fin (L t + R t) → Bool)
    (ρ : ℕ → PairIndex n → ℝ)
    (hρ0 : ∀ t p, 0 ≤ ρ t p) (hρ1 : ∀ t p, ρ t p ≤ 1)
    (hleaf : ∀ t v, pushLaw (Q t) (sample t v) = uniformWordLaw (L t + R t))
    (hpair : ∀ t p, pushLaw (Q t)
        (jointPair (sample t) lowerEndpoint upperEndpoint p) =
      pairIID (I := Fin (L t + R t)) (ρ t p) (by linarith [hρ0 t p]) (hρ1 t p))
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun t => eventMass (Q t)
      (familyFailure (sample t) lowerEndpoint upperEndpoint (ρ t) (hR t) ε))
      atTop (𝓝 0) := by
  sorry

end DivergingKmersChallenge
