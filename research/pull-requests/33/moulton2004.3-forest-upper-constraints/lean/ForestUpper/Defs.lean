import Mathlib

/-! Combinatorial coordinates for semilabelled forests. Local hierarchies are
orientations of compatible split systems; degenerate clusters are ignored by `Below`.
The graph/hierarchy representation theorem is classical background, not a Lean axiom.
-/

-- BEGIN SHARED DEFINITIONS
namespace ForestUpper

variable {α : Type*}

/-- Disjointness written pointwise to keep the formal development elementary. -/
def Apart (A B : Set α) : Prop := ∀ x, x ∈ A → x ∈ B → False

/-- A hierarchy, with empty and full clusters permitted as redundant coordinates. -/
def Laminar (H : Set (Set α)) : Prop :=
  ∀ A ∈ H, ∀ B ∈ H, A ⊆ B ∨ B ⊆ A ∨ Apart A B

structure Partition (α : Type*) where
  blocks : Set (Set α)
  nonempty : ∀ B ∈ blocks, B.Nonempty
  cover : ∀ x, ∃ B ∈ blocks, x ∈ B
  apart : ∀ B ∈ blocks, ∀ C ∈ blocks, B ≠ C → Apart B C

structure Forest (α : Type*) where
  partition : Partition α
  clades : Set α → Set (Set α)
  within : ∀ B ∈ partition.blocks, ∀ S ∈ clades B, S ⊆ B
  laminar : ∀ B ∈ partition.blocks, Laminar (clades B)

/-- A cluster cuts the two sets onto opposite sides of its associated split. -/
def Separates (S A B : Set α) : Prop :=
  (A ⊆ S ∧ Apart S B) ∨ (B ⊆ S ∧ Apart S A)

/-- The split of S restricts on B to the split C | (B \ C), either way round. -/
def Restricts (S B C : Set α) : Prop := S ∩ B = C ∨ B \ S = C

def Active (B C : Set α) : Prop := C.Nonempty ∧ (B \ C).Nonempty

/-- The original Tuffley conditions O1, O2(i), O2(ii), in cluster coordinates. -/
def Below (F G : Forest α) : Prop :=
  (∀ B ∈ F.partition.blocks, ∃ A ∈ G.partition.blocks, B ⊆ A ∧
    ∀ C ∈ F.clades B, Active B C →
      ∃ S ∈ G.clades A, Restricts S B C) ∧
  (∀ B ∈ F.partition.blocks, ∀ C ∈ F.partition.blocks, B ≠ C →
    ∀ A ∈ G.partition.blocks, B ⊆ A → C ⊆ A →
      ∃ S ∈ G.clades A, Separates S B C)

/-- Glue the rooted component trees to one new central vertex. -/
def Completion (F : Forest α) : Set (Set α) :=
  F.partition.blocks ∪ {S | ∃ B ∈ F.partition.blocks, S ∈ F.clades B}

def HasUpper (Fs : Set (Forest α)) : Prop := ∃ G, ∀ F ∈ Fs, Below F G

def ValidDemand (d : Set α × Set α) : Prop :=
  d.1.Nonempty ∧ d.2.Nonempty ∧ Apart d.1 d.2

/-- Component-edge display constraints and separation of distinct components. -/
def Constraints (F : Forest α) : Set (Set α × Set α) :=
  {d | (∃ B ∈ F.partition.blocks, ∃ C ∈ F.clades B,
      Active B C ∧ d = (C, B \ C)) ∨
    (∃ B ∈ F.partition.blocks, ∃ C ∈ F.partition.blocks,
      B ≠ C ∧ d = (B, C))}

def AllConstraints (Fs : Set (Forest α)) : Set (Set α × Set α) :=
  {d | ∃ F ∈ Fs, d ∈ Constraints F}

def Compatible (D : Set (Set α × Set α)) : Prop :=
  ∃ H, Laminar H ∧ ∀ d ∈ D, ∃ S ∈ H, Separates S d.1 d.2

/-- Resolving every taxon into its own leaf adds only singleton clusters. -/
def AddSingletons (H : Set (Set α)) : Set (Set α) :=
  H ∪ {S | ∃ x, S = {x}}

/-- At most two nonsingleton blocks; all unused taxa are singleton blocks. -/
def AtomBlocks (A B : Set α) : Set (Set α) :=
  {C | C = A ∨ C = B ∨ ∃ x, x ∉ A ∧ x ∉ B ∧ C = {x}}

def SamePartition (P : Partition α) (Fs : Set (Forest α)) : Prop :=
  ∀ F ∈ Fs, F.partition.blocks = P.blocks

def UnionClades (Fs : Set (Forest α)) (B : Set α) : Set (Set α) :=
  {C | ∃ F ∈ Fs, C ∈ F.clades B}

/-- Inputs have been oriented at a fixed chosen taxon of each component. -/
def RootedAt (Fs : Set (Forest α)) (r : Set α → α) : Prop :=
  ∀ F ∈ Fs, ∀ B ∈ F.partition.blocks, ∀ C ∈ F.clades B, r B ∉ C

/-- Canonical edge coordinates contain no empty clusters. -/
def ProperClades (Fs : Set (Forest α)) : Prop :=
  ∀ F ∈ Fs, ∀ B ∈ F.partition.blocks, ∀ C ∈ F.clades B, C.Nonempty

/-- Explicit canonical join when the componentwise cluster union is laminar. -/
def unionForest (P : Partition α) (Fs : Set (Forest α))
    (hpart : SamePartition P Fs)
    (hcompat : ∀ B ∈ P.blocks, Laminar (UnionClades Fs B)) : Forest α where
  partition := P
  clades := UnionClades Fs
  within := by
    intro B hB C hC
    obtain ⟨F, hF, hCF⟩ := hC
    exact F.within B ((hpart F hF).symm ▸ hB) C hCF
  laminar := hcompat


end ForestUpper
-- END SHARED DEFINITIONS
