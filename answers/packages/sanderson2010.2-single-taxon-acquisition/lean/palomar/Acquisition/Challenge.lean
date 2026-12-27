module
public import Mathlib

/-! # Taxon acquisition and the four-way partition criterion -/
@[expose] public section
namespace Acquisition

/-- The three distinguished taxa and the ordinary taxa of the Set Cover instance. -/
inductive Taxon (U : Type*) where
  | a | b | c | item (x : U)
  deriving DecidableEq

/-- The initial three fixed loci and one editable locus for each candidate index. -/
inductive Locus (I : Type*) where
  | omitA | omitB | anchors | candidate (i : I)
  deriving DecidableEq

variable {U I : Type*}

/-- Incidence after selecting a set P of purchases, each of which sequences a at its locus. -/
def present (S : I → Set U) (P : Set I) : Locus I → Taxon U → Prop
  | .omitA, t => t ≠ .a
  | .omitB, t => t ≠ .b
  | .anchors, .item _ => False
  | .anchors, _ => True
  | .candidate i, .a => i ∈ P
  | .candidate _, .b | .candidate _, .c => True
  | .candidate i, .item x => x ∈ S i

/-- Every partition into four nonempty parts has representatives in a common locus. -/
def FourWay {X L : Type*} (M : L → X → Prop) : Prop :=
  ∀ f : X → Fin 4, Function.Surjective f → ∃ l, ∀ j, ∃ x, M l x ∧ f x = j

def Covers (S : I → Set U) (P : Set I) : Prop :=
  ∀ x, ∃ i ∈ P, x ∈ S i

end Acquisition

namespace Acquisition
variable {X L : Type*}

/-- A row meets every part of this four-colouring. -/
def Hits (q : X → Fin 4) (r : X → Prop) : Prop :=
  ∀ j, ∃ t, r t ∧ q t = j

/-- Each eligible row can receive a single designated taxon. Rows outside E are frozen. -/
def augment (M : L → X → Prop) (x : L → X) (P : Set L) (i : L) (t : X) : Prop :=
  M i t ∨ (i ∈ P ∧ t=x i)

end Acquisition

namespace Acquisition.UnitCost
open Finset

variable {U I : Type*} [DecidableEq U] [DecidableEq I]

/-- Fixed quartet rows are present exactly when they omit one of the two
designated taxa. The three-anchor row is present separately. -/
inductive Row (X I : Type*) [DecidableEq X] where
  | fixed (Q : {L : Finset (Taxon X) // L.card=4 ∧ ¬(Taxon.a∈L ∧ Taxon.b∈L)})
  | anchors
  | candidate (i : I)

noncomputable instance {X : Type*} {I : Type*} [DecidableEq X] : DecidableEq (Row X I) :=
  Classical.decEq _

def initial {m : ℕ} (S : I → Set U) (r : Row (U×Fin m) I) (t : Taxon (U×Fin m)) : Prop :=
  Row.rec (motive := fun _ => Prop)
    (fun Q => t∈Q.val)
    (Taxon.rec (motive := fun _ => Prop) True True True (fun _ => False) t)
    (fun i => Taxon.rec (motive := fun _ => Prop) False True True (fun p => p.1∈S i) t) r

abbrev Edits (U I : Type*) [DecidableEq U] (m : ℕ) := Finset (Row (U×Fin m) I × Taxon (U×Fin m))

def augmented {m : ℕ} (S : I → Set U) (P : Edits U I m)
    (r : Row (U×Fin m) I) (t : Taxon (U×Fin m)) : Prop := initial S r t ∨ (r,t)∈P

end Acquisition.UnitCost

namespace AcquisitionChallenge
open Acquisition
variable {U I : Type*} (S : I → Set U)

/-- Every plan is decisive in the four-way sense precisely when its indices cover. -/
theorem exact_correspondence (P : Set I) : FourWay (present S P) ↔ Covers S P := by
  sorry

/-- The initial loci already cover every pair of taxa. -/
theorem complete_pairs (x y : Taxon U) : ∃ l, present S ∅ l x ∧ present S ∅ l y := by
  sorry

/-- For every budget and every nonnegative integer cost function, the same
finite subsets give a feasible acquisition or a feasible set cover. -/
theorem budget_equivalent [DecidableEq I] (cost : I → ℕ) (B : ℕ) :
    (∃ P : Finset I, (∑ i ∈ P, cost i) ≤ B ∧ FourWay (present S (P : Set I))) ↔
    ∃ P : Finset I, (∑ i ∈ P, cost i) ≤ B ∧ Covers S (P : Set I) := by
  sorry

/-- On an arbitrary starting matrix, a plan covers exactly the missing partitions
hit by one of its individually augmented rows. -/
theorem missing_partitions {X L : Type*} (M : L → X → Prop) (x : L → X) (P : Set L) :
    FourWay (augment M x P) ↔
      ∀ q : X → Fin 4, Function.Surjective q → (¬ ∃ i, Hits q (M i)) →
        ∃ i ∈ P, Hits q (fun t => M i t ∨ t=x i) := by
  sorry

/-- For coverable finite set systems and arbitrary unit-price missing-cell purchases,
cloning gives exactly the same achievable budgets as in the input Set Cover. -/
theorem unrestricted [DecidableEq U] [DecidableEq I] [Fintype U] [Fintype I]
    (S : I → Set U) (coverable : ∀ x, ∃ i, x∈S i) (B : ℕ) :
    (∃ P : UnitCost.Edits U I (5*Fintype.card U+1),
      (∀ e∈P, ¬ UnitCost.initial S e.1 e.2) ∧
      FourWay (UnitCost.augmented S P) ∧ P.card≤B) ↔
    ∃ C : Finset I, Covers S (C : Set I) ∧ C.card≤B := by
  sorry

end AcquisitionChallenge
