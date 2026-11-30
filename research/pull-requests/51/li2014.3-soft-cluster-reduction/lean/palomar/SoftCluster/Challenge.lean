import Mathlib

/-! Independent Palomar challenge. Only Mathlib and literal definitions are imported.
The intentional proof holes below are not part of the proof development. -/
noncomputable section
namespace SoftCluster
variable {α : Type*} [DecidableEq α]

-- BEGIN SHARED DEFINITIONS
variable {α : Type*} [DecidableEq α]

/-- Ordinary compatibility of rooted clusters. -/
def Compatible (A B : Finset α) : Prop :=
  A ⊆ B ∨ B ⊆ A ∨ Disjoint A B

def Crosses (A B : Finset α) : Prop := ¬ Compatible A B

/-- The adjoint of the input family: clusters compatible with every input cluster. -/
def Stable (F : Finset (Finset α)) (A : Finset α) : Prop :=
  ∀ C ∈ F, Compatible A C

def Hierarchy (H : Finset (Finset α)) : Prop :=
  ∀ A ∈ H, ∀ B ∈ H, Compatible A B

def FullHierarchy [Fintype α] (H : Finset (Finset α)) : Prop :=
  Hierarchy H ∧ Finset.univ ∈ H ∧ ∀ a : α, {a} ∈ H

/-- An edge of the Hasse diagram of a cluster hierarchy, directed from parent to child. -/
def Child (H : Finset (Finset α)) (P C : Finset α) : Prop :=
  C ∈ H ∧ C ⊂ P ∧ ∀ D ∈ H, C ⊂ D → D ⊂ P → False

/-- An existing node cluster or a union of sibling child subtrees.
The empty union is allowed here; nontrivial questions separately require at least two taxa. -/
def SiblingUnion (H : Finset (Finset α)) (A : Finset α) : Prop :=
  A ∈ H ∨ ∃ P ∈ H, ∃ K : Finset (Finset α),
    (∀ C ∈ K, Child H P C) ∧ A = K.biUnion id

/-- One arbitrary legal inflation. The executable reference implementation fixes the
input order; the theorem proves that all choices have the same completed result. -/
def advance (F : Finset (Finset α)) (A : Finset α) : Finset α := by
  classical
  exact if h : ∃ C, C ∈ F ∧ Crosses A C then A ∪ Classical.choose h else A

def closureFuel (F : Finset (Finset α)) : ℕ → Finset α → Finset α
  | 0, A => A
  | k + 1, A => closureFuel F k (advance F A)

def close [Fintype α] (F : Finset (Finset α)) (A : Finset α) : Finset α :=
  closureFuel F (Fintype.card α) A

def PairCandidate [Fintype α] (F : Finset (Finset α)) (A : Finset α) : Prop :=
  ∃ a b : α, a ≠ b ∧ A = close F {a, b}

def MinimalNontrivial (F : Finset (Finset α)) (A : Finset α) : Prop :=
  Stable F A ∧ 2 ≤ A.card ∧
    ∀ B, Stable F B → 2 ≤ B.card → B ⊆ A → B = A

def MinimumNontrivial (F : Finset (Finset α)) (A : Finset α) : Prop :=
  Stable F A ∧ 2 ≤ A.card ∧
    ∀ B, Stable F B → 2 ≤ B.card → A.card ≤ B.card

/-- A literal productive closure trace, allowing any choice of crossed input cluster. -/
inductive Inflate (F : Finset (Finset α)) : Finset α → Finset α → Prop
  | step (A C : Finset α) (hC : C ∈ F) (hcross : Crosses A C) :
      Inflate F A (A ∪ C)
-- END SHARED DEFINITIONS

section
variable [Fintype α]
-- BEGIN EXCHANGE DEFINITIONS
/-- A full hierarchy consisting of nonempty input-compatible clusters. -/
def Admissible (F H : Finset (Finset α)) : Prop :=
  FullHierarchy H ∧ ∅ ∉ H ∧ ∀ C ∈ H, Stable F C

/-- Move taxon `b` beside `a`: take the inverse image of the map `b ↦ a`.
The inverse image of the old singleton `b` is empty. -/
def move (a b : α) (B : Finset α) : Finset α :=
  Finset.univ.filter (fun x => (if x = b then a else x) ∈ B)

/-- Restore the two leaf singletons after moving `b` beside `a`. -/
def movedHierarchy (a b : α) (H : Finset (Finset α)) : Finset (Finset α) :=
  insert {a} (insert {b} ((H.image (move a b)).erase ∅))

def MaximumHierarchy (F H : Finset (Finset α)) : Prop :=
  Admissible F H ∧ ∀ K, Admissible F K → K.card ≤ H.card
-- END EXCHANGE DEFINITIONS
end

-- BEGIN QUOTIENT DEFINITIONS
/-- `none` is the new taxon representing A; all outside taxa retain their identity. -/
abbrev Quotient (A : Finset α) := Option {x : α // x ∉ A}

def collapse (A : Finset α) (x : α) : Quotient A :=
  if h : x ∈ A then none else some ⟨x, h⟩

def push (A C : Finset α) : Finset (Quotient A) := C.image (collapse A)

def pull [Fintype α] (A : Finset α) (B : Finset (Quotient A)) : Finset α :=
  Finset.univ.filter (fun x => collapse A x ∈ B)

def quotientFamily (A : Finset α) (F : Finset (Finset α)) :
    Finset (Finset (Quotient A)) := F.image (push A)

def projectHierarchy (A : Finset α) (H : Finset (Finset α)) :
    Finset (Finset (Quotient A)) := H.image (push A)

def leafFamily (A : Finset α) : Finset (Finset α) := A.image (fun x => {x})

def liftHierarchy [Fintype α] (A : Finset α) (H : Finset (Finset (Quotient A))) :
    Finset (Finset α) := H.image (pull A) ∪ leafFamily A

def Saturated (A C : Finset α) : Prop := A ⊆ C ∨ Disjoint A C
-- END QUOTIENT DEFINITIONS

universe u
-- BEGIN GREEDY DEFINITIONS
/-- A complete sequence ends at one quotient taxon. Each step contracts an
arbitrary inclusion-minimal nontrivial stable cluster. The length includes
the final contraction of all remaining taxa. -/
inductive GreedyRun : {α : Type u} → [DecidableEq α] → [Fintype α] →
    Finset (Finset α) → ℕ → Prop
  | stop {α : Type u} [DecidableEq α] [Fintype α]
      (F : Finset (Finset α)) (single : Fintype.card α = 1) :
      GreedyRun F 0
  | step {α : Type u} [DecidableEq α] [Fintype α]
      (F : Finset (Finset α)) (A : Finset α) (minimal : MinimalNontrivial F A)
      {k : ℕ} (tail : GreedyRun (quotientFamily A F) k) :
      GreedyRun F (k + 1)
-- END GREEDY DEFINITIONS

end SoftCluster

namespace SoftClusterChallenge
open SoftCluster
universe u
variable {α : Type u} [DecidableEq α] [Fintype α]

theorem soft_cluster_iff (H : Finset (Finset α)) (hH : FullHierarchy H)
    (A : Finset α) (hsize : 2 ≤ A.card) :
    Stable H A ↔ SiblingUnion H A := by
  sorry

theorem common_soft_cluster_iff (P : Finset (Finset (Finset α)))
    (hP : ∀ H ∈ P, FullHierarchy H) (A : Finset α) (hsize : 2 ≤ A.card) :
    Stable (P.biUnion id) A ↔ ∀ H ∈ P, SiblingUnion H A := by
  sorry

theorem crossing_forces {A B C : Finset α} (hcross : Crosses A C)
    (hAB : A ⊆ B) (hBC : Compatible B C) : C ⊆ B := by
  sorry

theorem crossing_grows {A C : Finset α} (h : Crosses A C) :
    A.card < (A ∪ C).card := by
  sorry

theorem closureFuel_terminates [Fintype α] (F : Finset (Finset α))
    (k : ℕ) (A : Finset α) (hbudget : Fintype.card α ≤ k + A.card) :
    Stable F (closureFuel F k A) := by
  sorry

theorem closure_spec [Fintype α] (F : Finset (Finset α)) (A : Finset α) :
    A ⊆ close F A ∧ Stable F (close F A) ∧
      ∀ B, Stable F B → A ⊆ B → close F A ⊆ B := by
  sorry

theorem terminal_run_unique [Fintype α] (F : Finset (Finset α)) {A B : Finset α}
    (h : Relation.ReflTransGen (Inflate F) A B) (hB : Stable F B) : B = close F A := by
  sorry

theorem closure_monotone [Fintype α] (F : Finset (Finset α)) {A B : Finset α}
    (hAB : A ⊆ B) : close F A ⊆ close F B := by
  sorry

theorem closure_idempotent [Fintype α] (F : Finset (Finset α)) (A : Finset α) :
    close F (close F A) = close F A := by
  sorry

theorem pair_candidate_spec [Fintype α] (F : Finset (Finset α)) {A : Finset α}
    (hA : PairCandidate F A) : Stable F A ∧ 2 ≤ A.card := by
  sorry

theorem minimal_is_pair_closure [Fintype α] (F : Finset (Finset α)) {A : Finset α}
    (hA : MinimalNontrivial F A) {a b : α} (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) :
    A = close F {a,b} := by
  sorry

theorem minimal_candidates_exact [Fintype α] (F : Finset (Finset α)) (A : Finset α) :
    MinimalNontrivial F A ↔
      PairCandidate F A ∧ ∀ B, PairCandidate F B → B ⊆ A → B = A := by
  sorry

theorem minimum_candidates_exact [Fintype α] (F : Finset (Finset α)) {A : Finset α}
    (hA : PairCandidate F A)
    (hmin : ∀ B, PairCandidate F B → A.card ≤ B.card) : MinimumNontrivial F A := by
  sorry

theorem stable_inter {F : Finset (Finset α)} {A B : Finset α}
    (hA : Stable F A) (hB : Stable F B) : Stable F (A ∩ B) := by
  sorry

theorem stable_sdiff_of_crossing {F : Finset (Finset α)} {A B : Finset α}
    (hA : Stable F A) (hB : Stable F B) (hcross : Crosses A B) :
    Stable F (A \ B) := by
  sorry

theorem minimal_large_is_strong {F : Finset (Finset α)} {A B : Finset α}
    (hA : MinimalNontrivial F A) (hcard : 3 ≤ A.card) (hB : Stable F B) :
    Compatible A B := by
  sorry

theorem pair_exchange {F H : Finset (Finset α)} (hH : Admissible F H)
    {a b : α} (hab : a ≠ b) (hp : Stable F {a, b}) :
    Admissible F (movedHierarchy a b H) ∧
      {a, b} ∈ movedHierarchy a b H ∧ H.card ≤ (movedHierarchy a b H).card := by
  sorry

theorem minimal_exchange (F H : Finset (Finset α)) (hH : Admissible F H)
    (A : Finset α) (hA : MinimalNontrivial F A) :
    ∃ K, Admissible F K ∧ A ∈ K ∧ H.card ≤ K.card := by
  sorry

theorem maximum_contains_minimal (F H : Finset (Finset α))
    (hH : MaximumHierarchy F H) (A : Finset α) (hA : MinimalNontrivial F A) :
    ∃ K, MaximumHierarchy F K ∧ A ∈ K ∧ K.card = H.card := by
  sorry

theorem stable_quotient_iff (F : Finset (Finset α)) (A : Finset α)
    (hA : A.Nonempty) (hstable : Stable F A) (B : Finset (Quotient A)) :
    Stable (quotientFamily A F) B ↔ Stable F (pull A B) := by
  sorry

theorem contracted_input_hierarchy (H : Finset (Finset α)) (hH : FullHierarchy H)
    (hempty : ∅ ∉ H) (A : Finset α) (hA : A.Nonempty) (hstable : Stable H A) :
    FullHierarchy (projectHierarchy A H) ∧ ∅ ∉ projectHierarchy A H := by
  sorry

theorem quotient_admissible (F H : Finset (Finset α)) (hH : Admissible F H)
    (A : Finset α) (hA : MinimalNontrivial F A) (hmem : A ∈ H) :
    Admissible (quotientFamily A F) (projectHierarchy A H) ∧
      H.card = (projectHierarchy A H).card + A.card := by
  sorry

theorem lift_admissible (F : Finset (Finset α)) (A : Finset α)
    (hA : MinimalNontrivial F A) (H : Finset (Finset (Quotient A)))
    (hH : Admissible (quotientFamily A F) H) :
    Admissible F (liftHierarchy A H) ∧ A ∈ liftHierarchy A H ∧
      (liftHierarchy A H).card = H.card + A.card := by
  sorry

theorem quotient_card (A : Finset α) :
    Fintype.card (Quotient A) + A.card = Fintype.card α + 1 := by
  sorry

theorem quotient_card_lt (A : Finset α) (hA : 2 ≤ A.card) :
    Fintype.card (Quotient A) < Fintype.card α := by
  sorry

theorem lift_project_eq (F H : Finset (Finset α)) (hH : Admissible F H)
    (A : Finset α) (hA : MinimalNontrivial F A) (hmem : A ∈ H) :
    liftHierarchy A (projectHierarchy A H) = H := by
  sorry

theorem greedy_run_exists [Nonempty α] (F : Finset (Finset α)) :
    ∃ k, GreedyRun F k := by
  sorry

theorem greedy_run_optimal {F : Finset (Finset α)} {k : ℕ}
    (run : GreedyRun F k) :
    ∃ H, MaximumHierarchy F H ∧ H.card = Fintype.card α + k := by
  sorry

theorem greedy_lengths_equal {F : Finset (Finset α)} {k l : ℕ}
    (first : GreedyRun F k) (second : GreedyRun F l) : k = l := by
  sorry

end SoftClusterChallenge
