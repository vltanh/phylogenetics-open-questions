import Mathlib

noncomputable section

/-!
Finite-topology Polya-urn model. A step records the base probability of the
current topology and the number of its preceding occurrences. The first
topology's base probability is included in the mixture weight.
-/

namespace ConcordanceAlpha

open MeasureTheory

structure UrnStep where
  base : ℝ
  previous : ℕ
  index : ℕ

def UrnStep.kernel (s : UrnStep) (a : ℝ) : ℝ :=
  (a * s.base + s.previous) / (a + (s.index + 1 : ℕ))

def UrnStep.fresh (s : UrnStep) : ℕ := if s.previous = 0 then 1 else 0

def UrnStep.smallLower (s : UrnStep) : ℝ :=
  (if s.previous = 0 then s.base else (s.previous : ℝ)) / (s.index + 2 : ℕ)

def UrnStep.smallUpper (s : UrnStep) : ℝ :=
  (s.base + s.previous) / (s.index + 1 : ℕ)

def UrnStep.largeLower (s : UrnStep) : ℝ := s.base / (s.index + 2 : ℕ)

def UrnStep.largeUpper (s : UrnStep) : ℝ := s.base + s.previous

def rowKernel (a : ℝ) : List UrnStep → ℝ
  | [] => 1
  | s :: ss => s.kernel a * rowKernel a ss

def freshCount : List UrnStep → ℕ
  | [] => 0
  | s :: ss => s.fresh + freshCount ss

def product (f : UrnStep → ℝ) : List UrnStep → ℝ
  | [] => 1
  | s :: ss => f s * product f ss

def ValidRow (ss : List UrnStep) : Prop := ∀ s ∈ ss, 0 < s.base

structure Model (ι : Type*) where
  weight : ι → ℝ
  row : ι → List UrnStep

def Valid {ι : Type*} (M : Model ι) : Prop :=
  ∀ i, 0 ≤ M.weight i ∧ ValidRow (M.row i)

def Evidence {ι : Type*} [Fintype ι] (M : Model ι) (a : ℝ) : ℝ :=
  ∑ i, M.weight i * rowKernel a (M.row i)

/-- The least number of post-first appearances among positive-likelihood GTMs. -/
def MinimumExponent {ι : Type*} (M : Model ι) (d : ℕ) : Prop :=
  (∀ i, 0 < M.weight i → d ≤ freshCount (M.row i)) ∧
    ∃ i, 0 < M.weight i ∧ freshCount (M.row i) = d

/-- The full, finite likelihood matrix, without discarding unobserved topologies. -/
def topologyModel (m t : ℕ) (p : Fin (t + 1) → ℝ)
    (L : Fin (m + 1) → Fin (t + 1) → ℝ) :
    Model (Fin (m + 1) → Fin (t + 1)) where
  weight g := p (g 0) * ∏ j, L j (g j)
  row g := List.ofFn fun i : Fin m =>
    { base := p (g i.succ)
      previous := (Finset.univ.filter fun j : Fin (m + 1) =>
        j.val < i.val + 1 ∧ g j = g i.succ).card
      index := i.val }

def DataEvidence (m t : ℕ) (p : Fin (t + 1) → ℝ)
    (L : Fin (m + 1) → Fin (t + 1) → ℝ) : ℝ → ℝ :=
  Evidence (topologyModel m t p L)

/-- Integer-shape Gamma kernel, with shape k+1 and rate b. -/
def gammaKernel (x : ℝ) (k : ℕ) (b : ℝ) : ℝ := x ^ k * Real.exp (-(b * x))

/-- Beta kernel, with shape parameters a and m+1. -/
def betaKernel (u a : ℝ) (m : ℕ) : ℝ :=
  Real.exp ((a - 1) * Real.log u) * (1 - u) ^ m

/-- Uniform normalized-concordance prior with the table/Beta/Gamma auxiliaries. -/
def augmentedKernel (c a v u : ℝ) (k m : ℕ) : ℝ :=
  c * a ^ k * v * (1 - u) ^ m *
    Real.exp (-v * (1 + a) + (a - 1) * Real.log u)

end ConcordanceAlpha

namespace ConcordanceAlphaChallenge

open ConcordanceAlpha MeasureTheory Set

theorem evidence_small_bounds {ι : Type*} [Fintype ι] {M : Model ι} {d : ℕ}
    (hv : Valid M) (hm : MinimumExponent M d) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ a : ℝ, 0 < a → a ≤ 1 →
      c * a ^ d ≤ Evidence M a ∧ Evidence M a ≤ C * a ^ d := by
  sorry

theorem evidence_large_bounds {ι : Type*} [Fintype ι] {M : Model ι} {d : ℕ}
    (hv : Valid M) (hm : MinimumExponent M d) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ a : ℝ, 1 ≤ a →
      c ≤ Evidence M a ∧ Evidence M a ≤ C := by
  sorry

theorem posterior_integrable_iff {ι : Type*} [Fintype ι] {M : Model ι} {d : ℕ}
    (hv : Valid M) (hm : MinimumExponent M d) (h : ℝ → ℝ)
    (hh : Measurable h) (hn : ∀ a : ℝ, 0 < a → 0 ≤ h a) :
    IntegrableOn (fun a => h a * Evidence M a) (Ioi 0) ↔
      IntegrableOn (fun a => h a * a ^ d) (Ioc 0 1) ∧ IntegrableOn h (Ioi 1) := by
  sorry

theorem normalizer_positive_iff {ι : Type*} [Fintype ι] {M : Model ι} {d : ℕ}
    (hv : Valid M) (hm : MinimumExponent M d) (h : ℝ → ℝ)
    (hn : ∀ a : ℝ, 0 < a → 0 ≤ h a)
    (hi : IntegrableOn (fun a => h a * Evidence M a) (Ioi 0)) :
    (0 < ∫ a in Ioi (0 : ℝ), h a * Evidence M a) ↔
      0 < volume (Function.support h ∩ Ioi (0 : ℝ)) := by
  sorry

theorem common_support_exponent_zero (m t : ℕ) (p : Fin (t + 1) → ℝ)
    (L : Fin (m + 1) → Fin (t + 1) → ℝ)
    (hp : ∀ j, 0 < p j) (hL : ∀ i j, 0 ≤ L i j)
    (hsupport : ∃ j, ∀ i, 0 < L i j) :
    MinimumExponent (topologyModel m t p L) 0 := by
  sorry

theorem data_posterior_integrable_iff (m t d : ℕ) (p : Fin (t + 1) → ℝ)
    (L : Fin (m + 1) → Fin (t + 1) → ℝ)
    (hp : ∀ j, 0 < p j) (hL : ∀ i j, 0 ≤ L i j)
    (hm : MinimumExponent (topologyModel m t p L) d)
    (h : ℝ → ℝ) (hh : Measurable h) (hn : ∀ a : ℝ, 0 < a → 0 ≤ h a) :
    IntegrableOn (fun a => h a * DataEvidence m t p L a) (Ioi 0) ↔
      IntegrableOn (fun a => h a * a ^ d) (Ioc 0 1) ∧ IntegrableOn h (Ioi 1) := by
  sorry

theorem common_support_propriety (m t : ℕ) (p : Fin (t + 1) → ℝ)
    (L : Fin (m + 1) → Fin (t + 1) → ℝ)
    (hp : ∀ j, 0 < p j) (hL : ∀ i j, 0 ≤ L i j)
    (hsupport : ∃ j, ∀ i, 0 < L i j)
    (h : ℝ → ℝ) (hh : Measurable h) (hn : ∀ a : ℝ, 0 < a → 0 ≤ h a) :
    IntegrableOn (fun a => h a * DataEvidence m t p L a) (Ioi 0) ↔
      IntegrableOn h (Ioi 0) := by
  sorry

theorem normalized_pairwise_concordance (a b : ℝ) (ha : 0 < a) (hb : b < 1) :
    ((1 + a * b) / (1 + a) - b) / (1 - b) = 1 / (1 + a) := by
  sorry

theorem table_expansion {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ) (j : ι → ℕ) (a : ℝ) :
    (∏ i, (a * p i + j i)) =
      ∑ S : Finset ι, a ^ S.card * (∏ i ∈ S, p i) * (∏ i ∈ Sᶜ, (j i : ℝ)) := by
  sorry

theorem bernoulli_factor (a p : ℝ) (j : ℕ) (z : ℝ) (ha : 0 < a) (hp : 0 < p) :
    ((j : ℝ) + a * p * z) / (a * p + j) =
      (1 - a * p / (a * p + j)) + (a * p / (a * p + j)) * z := by
  sorry

theorem concordance_prior_mixture (a : ℝ) (ha : 0 < a) :
    (∫ v : ℝ in Ioi 0, v * Real.exp (-((1 + a) * v))) = (1 / (1 + a)) ^ 2 := by
  sorry

theorem concentration_conditional (c a v u : ℝ) (k m : ℕ) :
    augmentedKernel c a v u k m =
      (c * v * (1 - u) ^ m * Real.exp (-v - Real.log u)) *
        gammaKernel a k (v - Real.log u) := by
  sorry

theorem rate_conditional (c a v u : ℝ) (k m : ℕ) :
    augmentedKernel c a v u k m =
      (c * a ^ k * (1 - u) ^ m * Real.exp ((a - 1) * Real.log u)) *
        gammaKernel v 1 (1 + a) := by
  sorry

theorem beta_conditional (c a v u : ℝ) (k m : ℕ) :
    augmentedKernel c a v u k m =
      (c * a ^ k * v * Real.exp (-v * (1 + a))) * betaKernel u a m := by
  sorry

theorem conditional_rates_positive (a v u : ℝ) (ha : 0 < a) (hv : 0 < v)
    (hu : 0 < u) (hu1 : u < 1) : 0 < v - Real.log u ∧ 0 < 1 + a := by
  sorry

end ConcordanceAlphaChallenge
