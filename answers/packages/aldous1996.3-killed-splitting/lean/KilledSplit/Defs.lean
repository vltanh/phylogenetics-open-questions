module
public import Mathlib

@[expose] public noncomputable section
-- BEGIN SHARED DEFINITIONS
namespace KilledSplit

inductive Tree where
  | leaf
  | fork (left right : Tree)
  deriving DecidableEq

/-- A tree with k binary forks has k+1 leaves. -/
def forks : Tree → ℕ
  | .leaf => 0
  | .fork t u => forks t + forks u + 1

/-- s k is the probability of a split before a killing event at k+2 tags. -/
def success (s : ℕ → ℝ) : Tree → ℝ
  | .leaf => 1
  | .fork t u => s (forks t + forks u) * success s t * success s u

/-- P gives the baseline probabilities within each sample size. This exact
factorization is equivalent to preservation after conditioning on complete survival
when the probability of that event is positive at every sample size. -/
def Preserved (P : Tree → ℝ) (s : ℕ → ℝ) : Prop :=
  ∃ z : ℕ → ℝ, ∀ t, P t * success s t = z (forks t) * P t

def comb : ℕ → Tree
  | 0 => .leaf
  | k+1 => .fork .leaf (comb k)

inductive Spinal : Tree → Prop where
  | leaf : Spinal .leaf
  | left {t} : Spinal t → Spinal (.fork .leaf t)
  | right {t} : Spinal t → Spinal (.fork t .leaf)

def race (splitRate killRate : ℝ) : ℝ := splitRate / (splitRate + killRate)

def tiltedBalance (b s₂ s₃ : ℝ) : ℝ := b*s₂ / (b*s₂+(1-b)*s₃)

end KilledSplit
-- END SHARED DEFINITIONS
