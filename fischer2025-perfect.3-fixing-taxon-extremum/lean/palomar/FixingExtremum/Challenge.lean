module

public import Mathlib.Tactic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! # The largest decisive quartet collection that fixing taxa fail to complete

The taxa are a finite set `U` in a type `α` with decidable equality, and a locus is a subset of
`U`: the taxa sampled at it. A collection of loci *covers* a four-subset of `U` when some locus
contains it; each covered quadruple is counted once, however many loci contain it
(`coveredQuartets`).

* *Decisive coverage* (`DecisiveCoverage`) is the four-way partition property: every partition of
  `U` into four nonempty blocks has a transversal, one taxon from each block, contained in one
  locus. Steel and Sanderson (2010, Theorem 2) proved that a collection has this property exactly
  when it is phylogenetically decisive, that is, when the restrictions of every binary unrooted tree
  on `U` to the loci determine the tree. Here the property is the definition, and their theorem is
  not formalized.
* *Fixing taxa* (Fischer and Pott 2025): a missing quadruple `F` is filled when some taxon `v`
  outside it has all four replacements `F - u + v`, `u ∈ F`, covered; this is repeated while it can
  be. `fixingPass` makes one round of all such fillings at once, and `terminal U D` is what is left
  of a family `D` of missing quadruples when no round changes anything. A collection is fixing taxon
  traceable when nothing is left: `Completes U (cover4 U Q)` for its covered quadruples `Q`.
  `terminal_eq_greatest_stable` shows that this is the largest stable subfamily of `D`, so it does
  not depend on the order in which the quadruples are filled.

The theorems:

* `fischer_pott_maximum`: for `n = |U| ≥ 6`, the largest number of quadruples that a decisive
  collection which is not fixing taxon traceable can cover is `C(n,4) - (3n - 13)`. This is
  Conjecture 1 of Fischer and Pott, whose construction attains the value.
* `dense_fixing_iff`: above that number, the fixing rule completes exactly for the decisive
  collections.
* `minimum_stable_deficit`: for `k ≥ 3` and `n ≥ k + 2`, the least size of a nonempty stable family
  of `k`-subsets of `U` that contains no cut (every partition of `U` into `k` nonempty blocks has a
  transversal outside the family) is `3(n - k) - 1`.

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

namespace FixingExtremumChallenge

open FixingExtremum

/-- What the fixing rule leaves of `D` is the largest stable subfamily of `D`: it is stable,
contained in `D`, and contains every stable subfamily of `D`. -/
theorem terminal_eq_greatest_stable {α : Type*} [DecidableEq α] (U : Finset α)
    (D : Finset (Finset α)) :
    Stable U (terminal U D) ∧ terminal U D ⊆ D ∧
      ∀ E ⊆ D, Stable U E → E ⊆ terminal U D := by
  sorry

/-- **Fischer and Pott's Conjecture 1.** On a set of `n ≥ 6` taxa, the largest number of covered
quadruples of a decisive collection of loci on which the fixing rule leaves a missing quadruple is
`C(n,4) - (3n - 13)`. -/
theorem fischer_pott_maximum {α : Type*} [DecidableEq α] (U : Finset α) (hn : 6 ≤ U.card) :
    IsGreatest {m : ℕ | ∃ loci : Finset (Finset α), DecisiveCoverage U loci ∧
        ¬Completes U (cover4 U (coveredQuartets U loci)) ∧ (coveredQuartets U loci).card = m}
      (U.card.choose 4 - (3 * U.card - 13)) := by
  sorry

/-- Above the maximum of `fischer_pott_maximum`, the fixing rule completes exactly for the
decisive collections. -/
theorem dense_fixing_iff {α : Type*} [DecidableEq α] {U : Finset α} {loci : Finset (Finset α)}
    (dense : U.card.choose 4 - (3 * U.card - 13) < (coveredQuartets U loci).card) :
    Completes U (cover4 U (coveredQuartets U loci)) ↔ DecisiveCoverage U loci := by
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
