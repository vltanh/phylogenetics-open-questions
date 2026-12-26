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

/-- Match indicators at one block given the sequence of retained modes. -/
def oneBlock : List Bool → Dist (List Bool)
  | [] => atom []
  | z :: zs => bind (bernoulli (matchProb z)) fun x =>
      bind (oneBlock zs) fun xs => atom (x :: xs)

/-- The probability of a strict majority of matches at a single block. -/
def blockWin (zs : List Bool) :=
  mass (oneBlock zs) (fun xs => xs.length < 2 * (xs.filter id).length)

/-- Conditional probability of at least k matches at one block. -/
def blockTail (zs : List Bool) (k : ℕ) :=
  mass (oneBlock zs) (fun xs => k ≤ (xs.filter id).length)

/-- Mode history for the scalar pulse. -/
def pulseModes (s : ℕ) :=
  List.replicate (5*s) false ++ List.replicate (10*s) true ++ List.replicate (5*s) false

/-- Retained modes at consecutive steps after the starting mode. -/
def modeHistory (δ : ℝ) : ℕ → Bool → Dist (List Bool)
  | 0, _ => atom []
  | m+1, z => bind (step δ z) fun next =>
      bind (modeHistory δ m next) fun rest => atom (next :: rest)

end Decoding
