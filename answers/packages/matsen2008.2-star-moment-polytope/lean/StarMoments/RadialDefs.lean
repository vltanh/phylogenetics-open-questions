module

public import StarMoments.LayerDefs

@[expose] public section

noncomputable section
open scoped Classical BigOperators

namespace StarMoments

variable {n : ℕ}

/-- Alternating binomial sums vanish on odd arguments. -/
def oddBalance (s : ℕ → ℝ) (k : ℕ) : Prop :=
  (∑ i ∈ Finset.range (k+1), (-1:ℝ)^i * (k.choose i : ℝ) * s i) = 0

/-- A parity sequence with alternating zeros in successive pairs. -/
def oscillating (s : ℕ → ℝ) : Prop :=
  s 0 = 1 ∧ (∀ k, 0 ≤ s k) ∧ (∀ j, s (4*j+4) = 0) ∧ (∀ j, s (4*j+3) = 0) ∧
  (∀ j, 0 < s (4*j+1)) ∧ (∀ j, 0 < s (4*j+2)) ∧
  ∀ t : ℕ, ¬ Even t → oddBalance s t

/-- A profile on supersets of a core indexed by the number of additional leaves. -/
def radial (R : Subsets n) (s : ℕ → ℝ) (X : Subsets n) : ℝ :=
  if R ⊆ X then s (X \ R).card else 0

/-- The mean of the values of a row at a fixed size within a given set. -/
def shellMean (T : Subsets n) (f : Profile n) (i : ℕ) : ℝ :=
  (∑ X ∈ T.powersetCard i, f X) / (T.card.choose i : ℝ)

/-- Add the marked deletions at free size k+1, compensating for the zero at size k. -/
def marked (R : Subsets n) (s : ℕ → ℝ) (k : ℕ)
    (a : Subsets n → Fin n) (X : Subsets n) : ℝ :=
  radial R s X - s k * level R Rᶜ k X +
    (s k * ((k+2).choose k : ℝ)) * level R Rᶜ (k+2) X +
    (s k * (k+1 : ℕ)) * lastRow R Rᶜ (k+1) a X

end StarMoments
