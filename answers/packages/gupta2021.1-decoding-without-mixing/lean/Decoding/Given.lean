module
public import Decoding.Model

@[expose] public noncomputable section
namespace Decoding

/-- Independent block choices conditional on the retained mode sequence. -/
def fixedTrace (b : ℕ) : List Bool → Dist (List (Fin b → Bool))
  | [] => atom []
  | z :: zs => bind (blockLaw b z) fun bits =>
      bind (fixedTrace b zs) fun more => atom (bits :: more)

/-- The scalar trace is high only in the middle half. -/
def pulse (s i : ℕ) : Bool := decide (5*s ≤ i ∧ i < 15*s)

/-- Fraction of equal bits minus fraction of unequal bits at a given lag. -/
def pulseCorrelation (s j : ℕ) : ℝ :=
  (∑ i ∈ Finset.range (20*s-j),
    if pulse s i = pulse s (i+j) then (1 : ℝ) else -1) / (20*s-j : ℕ)

end Decoding
