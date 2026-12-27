import Mathlib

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

namespace ForestUpper
variable {α : Type*}

lemma apart_symm {A B : Set α} (h : Apart A B) : Apart B A := by
  intro x hx hy
  exact h x hy hx

theorem constraints_valid (F : Forest α) :
    ∀ d ∈ Constraints F, ValidDemand d := by
  intro d hd
  rcases hd with ⟨B, hB, C, hC, ⟨hne, hdiff⟩, rfl⟩ |
    ⟨B, hB, C, hC, hBC, rfl⟩
  · exact ⟨hne, hdiff, fun x hx hy => hy.2 hx⟩
  · exact ⟨F.partition.nonempty B hB, F.partition.nonempty C hC,
      F.partition.apart B hB C hC hBC⟩

lemma singleton_apart {x : α} {B : Set α} (h : x ∉ B) : Apart ({x} : Set α) B := by
  intro y hy hB
  have : y = x := Set.mem_singleton_iff.mp hy
  subst y
  exact h hB

lemma sides_ne {A B : Set α} (hA : A.Nonempty) (hAB : Apart A B) : A ≠ B := by
  intro h
  obtain ⟨x, hx⟩ := hA
  exact hAB x hx (h ▸ hx)

/-- The explicit rank-zero character belonging to one nondegenerate separation demand. -/
def atomPartition (d : Set α × Set α) (hv : ValidDemand d) : Partition α where
  blocks := AtomBlocks d.1 d.2
  nonempty := by
    intro C hC
    rcases hC with rfl | rfl | ⟨x, _, _, rfl⟩
    · exact hv.1
    · exact hv.2.1
    · exact ⟨x, by simp⟩
  cover := by
    intro x
    by_cases ha : x ∈ d.1
    · exact ⟨d.1, Or.inl rfl, ha⟩
    by_cases hb : x ∈ d.2
    · exact ⟨d.2, Or.inr (Or.inl rfl), hb⟩
    exact ⟨{x}, Or.inr (Or.inr ⟨x, ha, hb, rfl⟩), by simp⟩
  apart := by
    intro C hC D hD hne
    rcases hC with rfl | rfl | ⟨x, hxA, hxB, rfl⟩
    · rcases hD with rfl | rfl | ⟨y, hyA, _, rfl⟩
      · exact (hne rfl).elim
      · exact hv.2.2
      · exact apart_symm (singleton_apart hyA)
    · rcases hD with rfl | rfl | ⟨y, _, hyB, rfl⟩
      · exact apart_symm hv.2.2
      · exact (hne rfl).elim
      · exact apart_symm (singleton_apart hyB)
    · rcases hD with rfl | rfl | ⟨y, _, _, rfl⟩
      · exact singleton_apart hxA
      · exact singleton_apart hxB
      · intro z hzX hzY
        have hzX' : z = x := Set.mem_singleton_iff.mp hzX
        have hzY' : z = y := Set.mem_singleton_iff.mp hzY
        have hxy : x = y := hzX'.symm.trans hzY'
        exact hne (congrArg (fun w : α => ({w} : Set α)) hxy)

def pointForest (P : Partition α) : Forest α where
  partition := P
  clades := fun _ => ∅
  within := by
    intro _ _ _ h
    exact h.elim
  laminar := by
    intro _ _ _ h
    exact h.elim

def Atomized (D : Set (Set α × Set α))
    (hv : ∀ d ∈ D, ValidDemand d) : Set (Forest α) :=
  {F | ∃ d, ∃ hd : d ∈ D, F = pointForest (atomPartition d (hv d hd))}

def OneNonsingleton (P : Partition α) : Prop :=
  ∀ B ∈ P.blocks, ∀ C ∈ P.blocks, B ≠ C →
    (∃ x, B = {x}) ∨ (∃ x, C = {x})

end ForestUpper

open ForestUpper
namespace ForestUpperChallenge
variable {α : Type*}

theorem completion_laminar (F : Forest α) : Laminar (Completion F) := by
  sorry

theorem hasUpper_iff_compatible [Nonempty α] (Fs : Set (Forest α)) :
    HasUpper Fs ↔ Compatible (AllConstraints Fs) := by
  sorry

theorem fixedPartition_iff {P : Partition α} {Fs : Set (Forest α)}
    (hne : Fs.Nonempty) (hpart : SamePartition P Fs) (r : Set α → α)
    (hr : ∀ B ∈ P.blocks, r B ∈ B) (hroot : RootedAt Fs r)
    (hproper : ProperClades Fs) :
    HasUpper Fs ↔ ∀ B ∈ P.blocks, Laminar (UnionClades Fs B) := by
  sorry

theorem unionForest_le_upper {P : Partition α} {Fs : Set (Forest α)}
    (hne : Fs.Nonempty) (hpart : SamePartition P Fs)
    (hcompat : ∀ B ∈ P.blocks, Laminar (UnionClades Fs B))
    {G : Forest α} (hG : ∀ F ∈ Fs, Below F G) :
    Below (unionForest P Fs hpart hcompat) G := by
  sorry

theorem forest_upper_rankZero_reduction [Nonempty α] (Fs : Set (Forest α)) :
    HasUpper Fs ↔ HasUpper (Atomized (AllConstraints Fs)
      (by
        rintro d ⟨F, hF, hd⟩
        exact constraints_valid F d hd)) := by
  sorry

theorem one_nonsingleton_common_upper [Nonempty α]
    (Ps : Set (Partition α)) (hsimple : ∀ P ∈ Ps, OneNonsingleton P) :
    HasUpper {F | ∃ P ∈ Ps, F = pointForest P} := by
  sorry

end ForestUpperChallenge
