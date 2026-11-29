module

public import Mathlib.Tactic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! # The definitions of the statements

The objects that the main theorems mention, as the Challenge states them: families of `k`-subsets
of a finite set of taxa, their stability, partitions and their transversals, the coverage of a
collection of loci, decisiveness, and the fixing rule on the uncovered quadruples. The block between
the markers is copied word for word into `palomar/FixingExtremum/Challenge.lean`. -/

@[expose] public section

-- BEGIN SHARED DEFINITIONS
namespace FixingExtremum

variable {α : Type*} [DecidableEq α]

/-- `D` is a family of `k`-subsets of `U`. -/
def Uniform (k : ℕ) (U : Finset α) (D : Finset (Finset α)) : Prop :=
  ∀ F ∈ D, F ⊆ U ∧ F.card = k

/-- `D` is stable in `U`: for every member `F` and every `y ∈ U` outside it, some set
`F - x + y` with `x ∈ F` is also a member. Equivalently, no `(k+1)`-subset of `U` contains exactly
one member of `D`. -/
def Stable (U : Finset α) (D : Finset (Finset α)) : Prop :=
  ∀ F ∈ D, ∀ y ∈ U, y ∉ F → ∃ x ∈ F, insert y (F.erase x) ∈ D

/-- `P` is a partition of `U` into `k` nonempty blocks. -/
def IsPartition (k : ℕ) (U : Finset α) (P : Finset (Finset α)) : Prop :=
  P.card = k ∧ (∀ B ∈ P, B.Nonempty) ∧ (∀ B ∈ P, B ⊆ U) ∧
  (∀ B ∈ P, ∀ C ∈ P, B ≠ C → Disjoint B C) ∧
  (∀ x ∈ U, ∃ B ∈ P, x ∈ B)

/-- `F` is a transversal of `P`: it has exactly one element in each block and none outside. -/
def Transversal (P : Finset (Finset α)) (F : Finset α) : Prop :=
  (∀ B ∈ P, (F ∩ B).card = 1) ∧ (∀ x ∈ F, ∃ B ∈ P, x ∈ B)

/-- `D` contains no cut: every partition of `U` into `k` nonempty blocks has a transversal outside
`D`. -/
def NoCut (k : ℕ) (U : Finset α) (D : Finset (Finset α)) : Prop :=
  ∀ P, IsPartition k U P → ∃ F, Transversal P F ∧ F ∉ D

/-- The quadruples of `U` outside `D`. -/
def cover4 (U : Finset α) (D : Finset (Finset α)) := U.powersetCard 4 \ D

/-- The covered quadruples of a collection of loci: the four-subsets of `U` contained in at least
one locus, each counted once. -/
def coveredQuartets (U : Finset α) (loci : Finset (Finset α)) :=
  (U.powersetCard 4).filter (fun F => ∃ L ∈ loci, F ⊆ L)

/-- A member `F` of the family `D` of uncovered sets can be fixed: some taxon `v ∈ U` outside `F`
has every replacement `F - u + v`, `u ∈ F`, outside `D`. -/
def Fixable (U : Finset α) (D : Finset (Finset α)) (F : Finset α) : Prop :=
  F ∈ D ∧ ∃ v ∈ U, v ∉ F ∧ ∀ u ∈ F, insert v (F.erase u) ∉ D

/-- A fixing step removes one set that can be fixed from the family of uncovered sets. -/
def FixingStep (U : Finset α) (D D' : Finset (Finset α)) : Prop :=
  ∃ F, Fixable U D F ∧ D' = D.erase F

/-- A collection of loci is fixing taxon traceable when fixing steps, starting from its uncovered
quadruples, fix all of them. -/
def FixingTaxonTraceable (U : Finset α) (loci : Finset (Finset α)) : Prop :=
  Relation.ReflTransGen (FixingStep U) (cover4 U (coveredQuartets U loci)) ∅

/-- A collection of loci is decisive: every partition of `U` into four nonempty blocks has a
transversal contained in one locus. Steel and Sanderson (2010, Theorem 2) proved that a collection
has this property exactly when the restrictions of every binary tree on `U` to its loci determine
the tree. -/
def DecisiveCoverage (U : Finset α) (loci : Finset (Finset α)) : Prop :=
  ∀ P, IsPartition 4 U P → ∃ F, Transversal P F ∧ ∃ L ∈ loci, F ⊆ L

end FixingExtremum
-- END SHARED DEFINITIONS
