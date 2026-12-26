module

public import Mathlib.Order.Setoid.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Card

/-! The split-system definition of the Tuffley order, and forced-merger closure.
The representation follows Moulton--Steel (2004), Sections 2--3, (O1)--(O2).
No graph-theoretic characterization or existence of a lower bound is assumed. -/

@[expose] public section

namespace Tuffley

variable {α : Type*}

/-- The equivalence class containing a taxon. -/
def block (R : Setoid α) (x : α) : Set α := {y | R x y}

/-- A semilabelled forest, represented by its component partition and oriented edge splits.
Both orientations of a split are stored. Within a component the splits are compatible.
By Buneman's split equivalence, these are precisely the usual semilabelled forests. -/
structure Forest (α : Type*) where
  component : Setoid α
  cut : Set α → Set α → Prop
  cut_symm : ∀ {A B}, cut A B → cut B A
  cut_nonempty : ∀ {A B}, cut A B → A.Nonempty ∧ B.Nonempty
  cut_disjoint : ∀ {A B}, cut A B → Disjoint A B
  cut_component : ∀ {A B}, cut A B → ∃ x, A ∪ B = block component x
  cut_compatible : ∀ {A B C D}, cut A B → cut C D → A ∪ B = C ∪ D →
    Disjoint A C ∨ Disjoint A D ∨ Disjoint B C ∨ Disjoint B D

/-- Some original edge separates the two entire blocks. -/
def Separated (F : Forest α) (R : Setoid α) (x y : α) : Prop :=
  ∃ A B, F.cut A B ∧ block R x ⊆ A ∧ block R y ⊆ B

/-- The source paper's order (O1), (O2)(i), (O2)(ii), in split coordinates. -/
def Below (G F : Forest α) : Prop :=
  G.component ≤ F.component ∧
  (∀ A B, G.cut A B → ∃ C D, F.cut C D ∧
    A = C ∩ (A ∪ B) ∧ B = D ∩ (A ∪ B)) ∧
  ∀ x y, F.component x y → ¬ G.component x y → Separated F G.component x y

/-- The rank-zero forest: one labelled vertex for each block. -/
def zeroForest (R : Setoid α) : Forest α where
  component := R
  cut := fun _ _ => False
  cut_symm := fun h => h.elim
  cut_nonempty := fun h => h.elim
  cut_disjoint := fun h => h.elim
  cut_component := fun h => h.elim
  cut_compatible := fun h => h.elim

variable {ι : Type*}

def HasCommonLowerBound (F : ι → Forest α) : Prop :=
  ∃ G, ∀ i, Below G (F i)

/-- A partition is the component partition of a rank-zero common lower bound. -/
def Admissible (F : ι → Forest α) (R : Setoid α) : Prop :=
  ∀ i, R ≤ (F i).component ∧
    ∀ x y, (F i).component x y → ¬ R x y → Separated (F i) R x y

/-- Blocks in the same source component which no source edge separates must merge. -/
def Forced (F : ι → Forest α) (R : Setoid α) (x y : α) : Prop :=
  ∃ i, (F i).component x y ∧ ¬ Separated (F i) R x y

/-- Simultaneously add the forced pairs and take equivalence closure. -/
def step (F : ι → Forest α) (R : Setoid α) : Setoid α :=
  Relation.EqvGen.setoid (fun x y => R x y ∨ Forced F R x y)

def stage (F : ι → Forest α) : ℕ → Setoid α
  | 0 => ⊥
  | n + 1 => step F (stage F n)

def Stable (F : ι → Forest α) (R : Setoid α) : Prop := step F R ≤ R

/-- A possibly asynchronous run. Each round adds any subset of the current forced pairs,
and may take their equivalence closure. This includes one-at-a-time merging. -/
inductive Derived (F : ι → Forest α) : Setoid α → Prop
  | initial : Derived F ⊥
  | advance {R S} : Derived F R → R ≤ S → S ≤ step F R → Derived F S

noncomputable def relationSize [Fintype α] (R : Setoid α) : ℕ := by
  classical
  exact (Finset.univ.filter (fun p : α × α => R p.1 p.2)).card

/-- A fixed polynomial bound on the number of simultaneous rounds. -/
def closure [Fintype α] (F : ι → Forest α) : Setoid α :=
  stage F (Fintype.card (α × α))

end Tuffley

namespace TuffleyChallenge

open Tuffley
variable {α ι : Type*} [Fintype α] {F : ι → Forest α} {R S : Setoid α}

theorem closure_stable (F : ι → Forest α) : Stable F (closure F) := by
  sorry

theorem common_lower_bound_iff :
    HasCommonLowerBound F ↔ ∀ i, closure F ≤ (F i).component := by
  sorry

theorem canonical_lower_bound (h : ∀ i, closure F ≤ (F i).component) :
    ∀ i, Below (zeroForest (closure F)) (F i) := by
  sorry

theorem finest_lower_partition {G : Forest α} (h : ∀ i, Below G (F i)) :
    closure F ≤ G.component := by
  sorry

theorem obstruction_iff : ¬ HasCommonLowerBound F ↔
    ∃ i x y, closure F x y ∧ ¬ (F i).component x y := by
  sorry

theorem terminal_unique (hd : Derived F R) (hs : Stable F R) : R = closure F := by
  sorry

end TuffleyChallenge
