module

public import Mathlib.Tactic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! # The largest decisive quartet collection that fixing taxa fail to complete

The taxa are a finite set `U` in a type `α` with decidable equality, and a locus is a subset of
`U`: the taxa sampled at it. A collection of loci *covers* a four-subset of `U` when some locus
contains it; each covered quadruple is counted once, however many loci contain it
(`coveredQuartets`).

* A collection is *decisive* (`DecisiveCoverage`) when every partition of `U` into four nonempty
  blocks has a transversal, one taxon from each block, contained in one locus. Steel and Sanderson
  (2010, Theorem 2) proved that a collection has this property exactly when the restrictions of
  every binary unrooted tree on `U` to its loci determine the tree.
* *Fixing taxa* (Fischer and Pott 2025): a fixing step removes from the family of uncovered
  quadruples a set `F` that some taxon `v` outside it fixes, all four replacements `F - u + v`,
  `u ∈ F`, being covered or already removed (`FixingStep`). A collection is *fixing taxon
  traceable* when fixing steps remove every uncovered quadruple (`FixingTaxonTraceable`).

The theorems:

* `fischer_pott_maximum`: for `n = |U| ≥ 6`, the largest number of quadruples that a decisive
  collection which is not fixing taxon traceable can cover is `C(n,4) - (3n - 13)`. This is
  Conjecture 1 of Fischer and Pott, whose construction attains the value.
* `dense_fixing_iff`: above that number, a collection is fixing taxon traceable exactly when it is
  decisive.
* `minimum_stable_deficit`: for `k ≥ 3` and `n ≥ k + 2`, the least size of a nonempty stable family
  of `k`-subsets of `U` that contains no cut (every partition of `U` into `k` nonempty blocks has a
  transversal outside the family) is `3(n - k) - 1`.
* `fixing_ends_with_largest_stable`: whatever the order of the steps, when no fixing step applies
  the family left is the largest stable subfamily of the family the steps started from.

Subtraction is on `ℕ`. In `fischer_pott_maximum` and `dense_fixing_iff`, `3n - 13 ≤ C(n,4)` when
`n ≥ 6`, so neither subtraction truncates there; in `minimum_stable_deficit`, `n - k ≥ 2`. -/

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

namespace FixingExtremumChallenge

open FixingExtremum

/-- Whatever the order of the fixing steps, when no step applies the family left is the largest
stable subfamily of the family `D₀` they started from. -/
theorem fixing_ends_with_largest_stable {α : Type*} [DecidableEq α] (U : Finset α)
    {D₀ D : Finset (Finset α)} (steps : Relation.ReflTransGen (FixingStep U) D₀ D)
    (done : ∀ D', ¬FixingStep U D D') :
    Stable U D ∧ D ⊆ D₀ ∧ ∀ E ⊆ D₀, Stable U E → E ⊆ D := by
  sorry

/-- **Fischer and Pott's Conjecture 1.** On a set of `n ≥ 6` taxa, the largest number of covered
quadruples of a decisive collection of loci that is not fixing taxon traceable is
`C(n,4) - (3n - 13)`. -/
theorem fischer_pott_maximum {α : Type*} [DecidableEq α] (U : Finset α) (hn : 6 ≤ U.card) :
    IsGreatest {m : ℕ | ∃ loci : Finset (Finset α), DecisiveCoverage U loci ∧
        ¬FixingTaxonTraceable U loci ∧ (coveredQuartets U loci).card = m}
      (U.card.choose 4 - (3 * U.card - 13)) := by
  sorry

/-- Above the maximum of `fischer_pott_maximum`, a collection is fixing taxon traceable exactly when
it is decisive. -/
theorem dense_fixing_iff {α : Type*} [DecidableEq α] {U : Finset α} {loci : Finset (Finset α)}
    (dense : U.card.choose 4 - (3 * U.card - 13) < (coveredQuartets U loci).card) :
    FixingTaxonTraceable U loci ↔ DecisiveCoverage U loci := by
  sorry

/-- For `k ≥ 3` and `n ≥ k + 2`, the least size of a nonempty stable family of `k`-subsets of a set
of `n` taxa that contains no cut is `3(n - k) - 1`. -/
theorem minimum_stable_deficit {α : Type*} [DecidableEq α] {k : ℕ} (U : Finset α) (hk : 3 ≤ k)
    (hn : k + 2 ≤ U.card) :
    IsLeast {m : ℕ | ∃ D : Finset (Finset α), Uniform k U D ∧ Stable U D ∧ NoCut k U D ∧
        D.Nonempty ∧ D.card = m}
      (3 * (U.card - k) - 1) := by
  sorry

end FixingExtremumChallenge
