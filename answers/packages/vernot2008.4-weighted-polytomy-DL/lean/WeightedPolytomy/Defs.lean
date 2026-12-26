module

public import Mathlib

@[expose] public section

open scoped BigOperators

namespace WeightedPolytomy

variable {S : Type} [DecidableEq S]

/-- The species supports of the two child clades of one binary gene vertex. -/
structure GeneVertex (S : Type) where
  first : Finset S
  second : Finset S
  first_nonempty : first.Nonempty
  second_nonempty : second.Nonempty

def support (g : GeneVertex S) : Finset S := g.first ∪ g.second

def crosses (g : GeneVertex S) (left right : Finset S) : Prop :=
  support g ⊆ left ∪ right ∧ (support g ∩ left).Nonempty ∧ (support g ∩ right).Nonempty

def separates (g : GeneVertex S) (left right : Finset S) : Prop :=
  (g.first ⊆ left ∧ g.second ⊆ right) ∨ (g.first ⊆ right ∧ g.second ⊆ left)

noncomputable def nSpec (genes : List (GeneVertex S)) (left right : Finset S) : ℕ := by
  classical
  exact (genes.filter fun g => decide (separates g left right)).length

noncomputable def nDup (genes : List (GeneVertex S)) (left right : Finset S) : ℕ := by
  classical
  exact (genes.filter fun g => decide (crosses g left right ∧ ¬ separates g left right)).length

noncomputable def edgeHits (g : GeneVertex S) (side : Finset S) : ℕ := by
  classical
  exact (if g.first ⊆ side ∧ ¬ support g ⊆ side then 1 else 0) +
    (if g.second ⊆ side ∧ ¬ support g ⊆ side then 1 else 0)

noncomputable def nHits (genes : List (GeneVertex S)) (side : Finset S) : ℕ :=
  (genes.map fun g => edgeHits g side).sum

noncomputable def nLoss (genes : List (GeneVertex S)) (left right : Finset S) : ℕ :=
  nHits genes left + nHits genes right - 2 * nSpec genes left right

def kingman (n left : ℕ) : ℚ :=
  2 / (((n - 1) * n.choose left : ℕ) : ℚ)

/-- Monomials represented as a polynomial in duplication cost over loss polynomials. -/
abbrev CostPoly := Polynomial (Polynomial ℚ)

noncomputable def costMonomial (d l : ℕ) : CostPoly :=
  Polynomial.monomial d (Polynomial.monomial l 1)

noncomputable def localMeasure (terms : List (ℚ × ℕ × ℕ)) : CostPoly :=
  (terms.map fun ⟨p,d,l⟩ =>
    Polynomial.C (Polynomial.C p) * costMonomial d l).sum

end WeightedPolytomy
