module

public import Mathlib.Data.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

noncomputable section

namespace RootBlob

open scoped BigOperators

variable {α : Type*}

/-- The symmetries and total resolution identity of a quartet kernel.  Repeated
samples use the natural clone convention: a repeated pair is resolved, whereas
three or four identical samples receive probability `1 / 3` for each resolution. -/
structure QuartetLaws (K : α → α → α → α → ℝ) : Prop where
  pair_left : ∀ a b c d, K a b c d = K b a c d
  pair_right : ∀ a b c d, K a b c d = K a b d c
  pair_swap : ∀ a b c d, K a b c d = K c d a b
  resolution : ∀ a b c d, K a b c d + K a c b d + K a d b c = 1

/-- Positivity of each two-leaf slice, proved from the concrete tree representation. -/
def KernelPSD [Fintype α] (K : α → α → α → α → ℝ) : Prop :=
  ∀ a b (w : α → ℝ), 0 ≤ ∑ c, ∑ d, w c * w d * K a b c d

/-- The four-linear quartet average. -/
def quartetForm [Fintype α] (K : α → α → α → α → ℝ)
    (f g h k : α → ℝ) : ℝ :=
  ∑ a, ∑ b, ∑ c, ∑ d, f a * g b * h c * k d * K a b c d

/-- A probability weight on a finite leaf set. -/
def IsProbability [Fintype α] (μ : α → ℝ) : Prop :=
  (∀ a, 0 ≤ μ a) ∧ ∑ a, μ a = 1

/-- `m` sampled lineages from each of two source populations. -/
abbrev Sample (m : ℕ) := Fin m ⊕ Fin m

/-- The empirical distribution on the first population's lineages. -/
def firstPopulation (m : ℕ) : Sample m → ℝ
  | Sum.inl _ => 1 / m
  | Sum.inr _ => 0

/-- The empirical distribution on the second population's lineages. -/
def secondPopulation (m : ℕ) : Sample m → ℝ
  | Sum.inl _ => 0
  | Sum.inr _ => 1 / m

/-- A family of quartet laws consistent under retaining two distinct samples from each source. -/
def PairConsistent (K : (m : ℕ) → Sample m → Sample m → Sample m → Sample m → ℝ)
    (q : ℝ) : Prop :=
  ∀ m, 2 ≤ m → ∀ i j k l : Fin m, i ≠ j → k ≠ l →
    K m (Sum.inl i) (Sum.inl j) (Sum.inr k) (Sum.inr l) = q

/-- Copies of a leaf make the matching pair a resolved cherry. -/
def CloneLaw {α : Type*} (K : α → α → α → α → ℝ) : Prop :=
  ∀ a c d, a ≠ c → a ≠ d → K a a c d = 1

variable {Ω : Type*} [Fintype Ω]

/-- Expected quartet kernel of a finite distribution on genealogies. -/
def mixtureKernel (p : Ω → ℝ) (K : Ω → α → α → α → α → ℝ)
    (a b c d : α) : ℝ := ∑ ω, p ω * K ω a b c d

end RootBlob
