import ForestUpper.Main

namespace ForestUpper

variable {α : Type*}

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

lemma atom_partition_convex {d : Set α × Set α} (hv : ValidDemand d)
    {H : Set (Set α)} (hsingle : ∀ x, ({x} : Set α) ∈ H)
    (hsep : ∃ S ∈ H, Separates S d.1 d.2) :
    ∀ C ∈ (atomPartition d hv).blocks,
      ∀ D ∈ (atomPartition d hv).blocks, C ≠ D →
        ∃ S ∈ H, Separates S C D := by
  intro C hC D hD hne
  rcases hC with rfl | rfl | ⟨x, hxA, hxB, rfl⟩
  · rcases hD with rfl | rfl | ⟨y, hyA, _, rfl⟩
    · exact (hne rfl).elim
    · exact hsep
    · exact ⟨{y}, hsingle y, Or.inr ⟨fun _ h => h, singleton_apart hyA⟩⟩
  · rcases hD with rfl | rfl | ⟨y, _, hyB, rfl⟩
    · obtain ⟨S, hS, h⟩ := hsep
      exact ⟨S, hS, separates_symm h⟩
    · exact (hne rfl).elim
    · exact ⟨{y}, hsingle y, Or.inr ⟨fun _ h => h, singleton_apart hyB⟩⟩
  · refine ⟨{x}, hsingle x, Or.inl ⟨fun _ h => h, ?_⟩⟩
    exact (atomPartition d hv).apart {x}
      (Or.inr (Or.inr ⟨x, hxA, hxB, rfl⟩)) D hD hne

/-- Partial-split compatibility is exactly common-upper existence for the atomized characters. -/
theorem compatible_iff_atomized_upper [Nonempty α] (D : Set (Set α × Set α))
    (hv : ∀ d ∈ D, ValidDemand d) :
    Compatible D ↔ HasUpper (Atomized D hv) := by
  constructor
  · intro h
    obtain ⟨H, hH, hsingle, hsat⟩ := compatible_resolved h
    refine ⟨connectedForest H hH, ?_⟩
    rintro F ⟨d, hd, rfl⟩
    constructor
    · intro B _
      refine ⟨Set.univ, by simp [connectedForest], Set.subset_univ B, ?_⟩
      intro _ hmem
      exact hmem.elim
    · intro B hB C hC hBC A _ _ _
      exact atom_partition_convex (hv d hd) hsingle (hsat d hd) B hB C hC hBC
  · rintro ⟨G, hG⟩
    refine ⟨Completion G, completion_laminar G, ?_⟩
    intro d hd
    have hF : pointForest (atomPartition d (hv d hd)) ∈ Atomized D hv :=
      ⟨d, hd, rfl⟩
    have hdem : d ∈ Constraints (pointForest (atomPartition d (hv d hd))) := by
      right
      exact ⟨d.1, Or.inl rfl, d.2, Or.inr (Or.inl rfl),
        sides_ne (hv d hd).1 (hv d hd).2.2, rfl⟩
    exact below_yields_constraints (hG _ hF) d hdem

/-- Main reduction: arbitrary input forests can be replaced by sparse rank-zero ones. -/
theorem forest_upper_rankZero_reduction [Nonempty α] (Fs : Set (Forest α)) :
    HasUpper Fs ↔ HasUpper (Atomized (AllConstraints Fs)
      (by
        rintro d ⟨F, hF, hd⟩
        exact constraints_valid F d hd)) := by
  exact (hasUpper_iff_compatible Fs).trans (compatible_iff_atomized_upper _ _)

/-- Every output partition has at most the two designated nonsingleton blocks. -/
theorem atom_blocks_two_sides (A B C : Set α) (hC : C ∈ AtomBlocks A B)
    (hnonsingle : ¬ ∃ x, C = {x}) : C = A ∨ C = B := by
  rcases hC with h | h | ⟨x, _, _, h⟩
  · exact Or.inl h
  · exact Or.inr h
  · exact (hnonsingle ⟨x, h⟩).elim

end ForestUpper

namespace ForestUpper
variable {α : Type*}

/-- At most one block can be nonsingleton. -/
def OneNonsingleton (P : Partition α) : Prop :=
  ∀ B ∈ P.blocks, ∀ C ∈ P.blocks, B ≠ C →
    (∃ x, B = {x}) ∨ (∃ x, C = {x})

theorem one_nonsingleton_common_upper [Nonempty α]
    (Ps : Set (Partition α)) (hsimple : ∀ P ∈ Ps, OneNonsingleton P) :
    HasUpper {F | ∃ P ∈ Ps, F = pointForest P} := by
  let H : Set (Set α) := AddSingletons ∅
  have hH : Laminar H := add_singletons_laminar (by
    intro A hA
    exact hA.elim)
  have hsingle : ∀ x, ({x} : Set α) ∈ H := fun x => Or.inr ⟨x, rfl⟩
  refine ⟨connectedForest H hH, ?_⟩
  rintro F ⟨P, hP, rfl⟩
  constructor
  · intro B _
    refine ⟨Set.univ, by simp [connectedForest], Set.subset_univ B, ?_⟩
    intro _ hmem
    exact hmem.elim
  · intro B hB C hC hBC A _ _ _
    rcases hsimple P hP B hB C hC hBC with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · exact ⟨{x}, hsingle x, Or.inl ⟨fun _ h => h,
        P.apart {x} hB C hC hBC⟩⟩
    · exact ⟨{x}, hsingle x, Or.inr ⟨fun _ h => h,
        P.apart {x} hC B hB (Ne.symm hBC)⟩⟩

end ForestUpper
