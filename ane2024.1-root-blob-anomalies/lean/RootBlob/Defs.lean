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

end RootBlob
