module

public import PLRDiameter.SpeciesDefs
public import Mathlib.Basic.Real.Basic

@[expose] public section

namespace PLRDiameter

/-- The full reconciliation space on the fixed, uniquely identified gene
population. Leaf order may vary; only the labelled population is fixed. -/
def InSpace (S : SpeciesShape) (c : Path → ℕ)
    (t : GeneTree SpeciesShape.Gene) : Prop :=
  t.Admissible S.leafSet SpeciesShape.assignment ∧
    t.leaves.Perm (S.genes [] c)

/-- Symmetric weighted path-and-label reconciliation distance, using actual
LCA matchings in the two directions. Their validity is part of IsDiameter. -/
def plrCost {G : Type} (a b : ℝ) (σ : G → Path)
    (t u : GeneTree G) (M N : GeneTree G → GeneTree G) : ℝ :=
  a * (totalPath σ t u M N : ℝ) + b * (totalLabel t u M N : ℝ)

/-- The candidate maximum for the path-dominant weight regime. -/
def diameterValue (S : SpeciesShape) (c : Path → ℕ) (a b : ℝ) : ℝ :=
  2 * a * (J S.leafSet SpeciesShape.assignment (S.genes [] c) : ℝ) +
    2 * b * ((S.occupied [] c - 1 : ℕ) : ℝ)

/-- A universal bound and an actual attaining pair state an exact diameter
without presupposing a finite-space enumeration or a supremum routine. -/
def IsDiameter (S : SpeciesShape) (c : Path → ℕ) (a b D : ℝ) : Prop :=
  (∀ (t u : GeneTree SpeciesShape.Gene)
      (M N : GeneTree SpeciesShape.Gene → GeneTree SpeciesShape.Gene),
    InSpace S c t → InSpace S c u →
      t.Matching u M → u.Matching t N →
        plrCost a b SpeciesShape.assignment t u M N ≤ D) ∧
  ∃ (t u : GeneTree SpeciesShape.Gene)
      (M N : GeneTree SpeciesShape.Gene → GeneTree SpeciesShape.Gene),
    InSpace S c t ∧ InSpace S c u ∧
      t.Matching u M ∧ u.Matching t N ∧
        plrCost a b SpeciesShape.assignment t u M N = D

end PLRDiameter
