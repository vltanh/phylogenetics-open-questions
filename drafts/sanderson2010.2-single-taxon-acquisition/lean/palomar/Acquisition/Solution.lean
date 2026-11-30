module
public import Acquisition.Cover
public import Acquisition.Partitions
public import Acquisition.UnitCost

/-! # Compared acquisition theorems -/
@[expose] public section
namespace AcquisitionChallenge
open Acquisition
variable {U I : Type*} (S : I → Set U)

/-- Every plan is decisive in the four-way sense precisely when its indices cover. -/
theorem exact_correspondence (P : Set I) : FourWay (present S P) ↔ Covers S P := by
  exact equivalence S P

/-- The initial loci already cover every pair of taxa. -/
theorem complete_pairs (x y : Taxon U) : ∃ l, present S ∅ l x ∧ present S ∅ l y := by
  exact pairwise_initial S x y

/-- For every budget and every nonnegative integer cost function, the same
finite subsets give a feasible acquisition or a feasible set cover. -/
theorem budget_equivalent [DecidableEq I] (cost : I → ℕ) (B : ℕ) :
    (∃ P : Finset I, (∑ i ∈ P, cost i) ≤ B ∧ FourWay (present S (P : Set I))) ↔
    ∃ P : Finset I, (∑ i ∈ P, cost i) ≤ B ∧ Covers S (P : Set I) := by
  exact budget_iff S cost B

/-- On an arbitrary starting matrix, a plan covers exactly the missing partitions
hit by one of its individually augmented rows. -/
theorem missing_partitions {X L : Type*} (M : L → X → Prop) (x : L → X) (P : Set L) :
    FourWay (augment M x P) ↔
      ∀ q : X → Fin 4, Function.Surjective q → (¬ ∃ i, Hits q (M i)) →
        ∃ i ∈ P, Hits q (fun t => M i t ∨ t=x i) := by
  exact partition_universe M x P

/-- For coverable finite set systems and arbitrary unit-price missing-cell purchases,
cloning gives exactly the same achievable budgets as in the input Set Cover. -/
theorem unrestricted [DecidableEq U] [DecidableEq I] [Fintype U] [Fintype I]
    (S : I → Set U) (coverable : ∀ x, ∃ i, x∈S i) (B : ℕ) :
    (∃ P : UnitCost.Edits U I (5*Fintype.card U+1),
      (∀ e∈P, ¬ UnitCost.initial S e.1 e.2) ∧
      FourWay (UnitCost.augmented S P) ∧ P.card≤B) ↔
    ∃ C : Finset I, Covers S (C : Set I) ∧ C.card≤B := by
  constructor
  · rintro ⟨P,_,ok,h⟩
    exact (UnitCost.unrestricted_budget_iff S coverable B).mp ⟨P,ok,h⟩
  · rintro ⟨C,ok,h⟩
    exact ⟨UnitCost.canonicalEdits C,UnitCost.canonical_fresh S C,
      UnitCost.cover_achieves S C ok,by simpa [UnitCost.canonical_card] using h⟩

end AcquisitionChallenge
