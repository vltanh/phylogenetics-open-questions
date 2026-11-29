module

public import Mathlib.Tactic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! # The definitions of the statements

The objects that the main theorems mention, as the Challenge states them: families of `k`-subsets
of a finite set of taxa, their stability, partitions and their transversals, the fixing procedure
on the missing quadruples, and the coverage of a collection of loci. The block between the markers
is copied word for word into `palomar/FixingExtremum/Challenge.lean`. -/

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

/-- One simultaneous pass of the fixing rule on a family `D` of missing sets: it keeps the members
of `D` that cannot be fixed, that is, those `F` such that every taxon `v ∈ U` outside `F` has some
replacement `F - u + v` still missing. -/
def fixingPass (U : Finset α) (D : Finset (Finset α)) : Finset (Finset α) :=
  D.filter (fun F => ∀ v ∈ U, v ∉ F → ∃ u ∈ F, insert v (F.erase u) ∈ D)

/-- `r` passes of the fixing rule. -/
def fixingPasses (U : Finset α) : ℕ → Finset (Finset α) → Finset (Finset α)
  | 0, D => D
  | r+1, D => fixingPasses U r (fixingPass U D)

/-- What the fixing rule leaves of `D`: `|D|` passes, after which no pass changes anything. -/
def terminal (U : Finset α) (D : Finset (Finset α)) := fixingPasses U D.card D

/-- The fixing rule fills every missing set of `D`. -/
def Completes (U : Finset α) (D : Finset (Finset α)) := terminal U D = ∅

/-- The quadruples of `U` outside `D`. -/
def cover4 (U : Finset α) (D : Finset (Finset α)) := U.powersetCard 4 \ D

/-- The covered quadruples of a collection of loci: the four-subsets of `U` contained in at least
one locus, each counted once. -/
def coveredQuartets (U : Finset α) (loci : Finset (Finset α)) :=
  (U.powersetCard 4).filter (fun F => ∃ L ∈ loci, F ⊆ L)

/-- The four-way partition property of Steel and Sanderson: every partition of `U` into four
nonempty blocks has a transversal contained in one locus. Steel and Sanderson (2010, Theorem 2)
prove that a collection of loci has it exactly when it is phylogenetically decisive. -/
def DecisiveCoverage (U : Finset α) (loci : Finset (Finset α)) : Prop :=
  ∀ P, IsPartition 4 U P → ∃ F, Transversal P F ∧ ∃ L ∈ loci, F ⊆ L

end FixingExtremum
-- END SHARED DEFINITIONS
