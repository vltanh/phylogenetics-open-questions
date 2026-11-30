import Mathlib

/-!
Finite definitions used in the probability and overlap components of the paper.
These definitions do not define the TKF91 CTMC. See COVERAGE.md for the exact boundary.
-/
namespace IndelSpectra

noncomputable section
open scoped BigOperators

/-- Mass of a finite set under a real nonnegative weight function. -/
def mass {Ω : Type*} (s : Finset Ω) (p : Ω → ℝ) : ℝ := ∑ x ∈ s, p x

/-- A finite mixture of conditional point masses. -/
def mixtureMass {Ω : Type*} (s : Finset Ω) (p k : Ω → ℝ) : ℝ :=
  ∑ x ∈ s, p x * k x

/-- The exact fair-binomial point probability. -/
def fairBinomial (n k : ℕ) : ℝ := (n.choose k : ℝ) / (2 : ℝ)^n

/-- Product of the independent coordinate-binomial point probabilities. -/
def coinKernel {ι : Type*} [Fintype ι] (n r : ι → ℕ) : ℝ :=
  ∏ j, fairBinomial (n j) (r j)

/-- Common mass on a finite set. The full countable overlap is its supremum. -/
def overlapOn {Ω : Type*} (s : Finset Ω) (p q : Ω → ℝ) : ℝ :=
  ∑ x ∈ s, min (p x) (q x)

/-- Error-sum contribution of a randomized binary test, with output-2 probability t. -/
def testErrorOn {Ω : Type*} (s : Finset Ω) (p q t : Ω → ℝ) : ℝ :=
  ∑ x ∈ s, (p x * t x + q x * (1 - t x))

/-- Pointwise mass extracted at each member of a finite list of atom slots. -/
def extracted {Ω J : Type*} [DecidableEq Ω] [Fintype J]
    (atom : J → Ω) (α : ℝ) (x : Ω) : ℝ :=
  ∑ j, if atom j = x then α else 0

end
end IndelSpectra
