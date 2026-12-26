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
