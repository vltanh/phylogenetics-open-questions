import ForestUpper.FixedPartition
import ForestUpper.RankZero

open ForestUpper
namespace ForestUpperChallenge
variable {α : Type*}

theorem completion_laminar (F : Forest α) : Laminar (Completion F) := by
  exact ForestUpper.completion_laminar F

theorem hasUpper_iff_compatible [Nonempty α] (Fs : Set (Forest α)) :
    HasUpper Fs ↔ Compatible (AllConstraints Fs) := by
  exact ForestUpper.hasUpper_iff_compatible Fs

theorem fixedPartition_iff {P : Partition α} {Fs : Set (Forest α)}
    (hne : Fs.Nonempty) (hpart : SamePartition P Fs) (r : Set α → α)
    (hr : ∀ B ∈ P.blocks, r B ∈ B) (hroot : RootedAt Fs r)
    (hproper : ProperClades Fs) :
    HasUpper Fs ↔ ∀ B ∈ P.blocks, Laminar (UnionClades Fs B) := by
  exact ForestUpper.fixedPartition_iff hne hpart r hr hroot hproper

theorem unionForest_le_upper {P : Partition α} {Fs : Set (Forest α)}
    (hne : Fs.Nonempty) (hpart : SamePartition P Fs)
    (hcompat : ∀ B ∈ P.blocks, Laminar (UnionClades Fs B))
    {G : Forest α} (hG : ∀ F ∈ Fs, Below F G) :
    Below (unionForest P Fs hpart hcompat) G := by
  exact ForestUpper.unionForest_le_upper hne hpart hcompat hG

theorem forest_upper_rankZero_reduction [Nonempty α] (Fs : Set (Forest α)) :
    HasUpper Fs ↔ HasUpper (Atomized (AllConstraints Fs)
      (by
        rintro d ⟨F, hF, hd⟩
        exact constraints_valid F d hd)) := by
  exact ForestUpper.forest_upper_rankZero_reduction Fs

theorem one_nonsingleton_common_upper [Nonempty α]
    (Ps : Set (Partition α)) (hsimple : ∀ P ∈ Ps, OneNonsingleton P) :
    HasUpper {F | ∃ P ∈ Ps, F = pointForest P} := by
  exact ForestUpper.one_nonsingleton_common_upper Ps hsimple

end ForestUpperChallenge
