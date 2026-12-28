module

public import CoupledQuartets.Model

@[expose] public section

noncomputable section

namespace CoupledQuartets


/-- Terminal information about the remainder of the genealogy, conditional on the first pair. -/
structure Completion (v : ℕ) (G : Type) [Fintype G] where
  above : Pair → G → ℝ
  below : QuartetState v → (Label → Slot) → Slot → Pair → G → ℝ
  root_total : ∀ p, ∑ g, above p g = 1
  total : ∀ s a j p, ∑ g, below s a j p g = 1
  root_nn : ∀ p g, 0 ≤ above p g
  nn : ∀ s a j p g, 0 ≤ below s a j p g

variable {v : ℕ} {G : Type} [Fintype G]

def merge (N : Network v) (C : Completion v G) (s : QuartetState v)
    (a : Label → Slot) (j : Slot) (p : Pair) (g : G) : ℝ :=
  if p.val.1 ∈ active s a j ∧ p.val.2 ∈ active s a j then
    (1 - keep N s a j) / (pairCount s a j : ℝ) * C.below s a j p g
  else 0

def history (N : Network v) (b : Bool) (C : Completion v G) :
    ℕ → QuartetState v → Pair → G → ℝ
  | 0, _, p, g => C.above p g / 6
  | k + 1, s, p, g =>
    if (latest s).val = 0 then C.above p g / 6 else
      ∑ a : Label → Slot, allocationMass N b s a *
        (merge N C s a 0 p g + keep N s a 0 * merge N C s a 1 p g +
          keep N s a 0 * keep N s a 1 * history N b C k (advance N s a) p g)

def project (H : Pair → G → ℝ) (i : Resolution) :=
  ∑ p with resolution p = i, ∑ g, H p g

end CoupledQuartets
