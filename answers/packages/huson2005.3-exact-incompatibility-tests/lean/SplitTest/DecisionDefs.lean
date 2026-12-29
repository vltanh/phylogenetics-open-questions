module

public import SplitTest.RateDefs
public import SplitTest.ThresholdDefs

@[expose] public section

noncomputable section
namespace SplitTest
open Finset
open scoped Classical BigOperators

variable {m n : ℕ}

/-- Uniform randomized risk requirements on observed binary site patterns. -/
def Works (φ : (Fin n → Pattern m) → ℝ) (δ α β : ℝ) :=
  admissible φ ∧
  ∀ p, Law p → UnitTable (meanTable p corr) →
    (Ties (meanTable p corr) → avg (iid n p) φ ≤ α) ∧
    ((∃ a b c d, Margin (meanTable p corr) a b c d δ) → 1-β ≤ avg (iid n p) φ)

def binaryTest (n m : ℕ) (α : ℝ) (x : Fin n → Pattern m) : ℝ :=
  if scan corr (radius n (2 * (4 * (m:ℝ))^2) α) x then 1 else 0

end SplitTest
