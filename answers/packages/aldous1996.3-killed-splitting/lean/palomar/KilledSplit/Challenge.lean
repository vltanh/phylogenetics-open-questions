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

namespace KilledSplitChallenge
open KilledSplit

theorem constant_success (s : ℕ → ℝ) (r : ℝ) (hr : ∀ k, s k=r) (t : Tree) :
    success s t = r ^ forks t := by sorry

theorem rotation_criterion (P : Tree → ℝ) (s : ℕ → ℝ) (hs : ∀ k, 0<s k)
    (left : ∀ k, P (.fork (.fork .leaf .leaf) (comb k)) ≠ 0)
    (right : ∀ k, P (.fork .leaf (.fork .leaf (comb k))) ≠ 0) :
    Preserved P s ↔ ∀ k, s k=s 0 := by sorry

theorem rate_ratio (splitRate κ : ℕ → ℝ) (hSplit : ∀ k, 0<splitRate k) (hκ : ∀ k, 0≤κ k) (k : ℕ) :
    race (splitRate k) (κ k) = race (splitRate 0) (κ 0) ↔ κ k / splitRate k = κ 0 / splitRate 0 := by sorry

theorem comb_exception (P : Tree → ℝ) (s : ℕ → ℝ)
    (support : ∀ t, P t ≠ 0 → Spinal t) : Preserved P s := by sorry

theorem quartet_formula (s : ℕ → ℝ) (hs : ∀ k, 0<s k) (b : ℝ) (hb : 0<b) (hb' : b<1) :
    let c := Tree.fork .leaf .leaf
    let bal := success s (.fork c c)
    let unbal := success s (comb 3)
    b*bal / (b*bal+(1-b)*unbal) = tiltedBalance b (s 0) (s 1) := by sorry

theorem split_intensities (x : ℝ) :
    2 * (1-x^3-(1-x)^3) = 3 * (1-x^2-(1-x)^2) := by sorry

theorem quartet_decreases (b a d κ : ℝ) (hb : 0<b) (hb' : b<1) (ha : 0<a)
    (had : a<d) (hk : 0<κ) : tiltedBalance b (race a κ) (race d κ) < b := by sorry

end KilledSplitChallenge
