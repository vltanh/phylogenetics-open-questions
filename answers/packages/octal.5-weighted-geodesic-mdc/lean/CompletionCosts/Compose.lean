module
public import CompletionCosts.Basic

@[expose] public noncomputable section
namespace CompletionCosts
open Finset

theorem restrictSelf {α : Type*} [DecidableEq α] (g : Tree α) :
    restrictClusters g (labels g) = clusters g := by
  ext A
  rw [restrictClusters, mem_erase, mem_image]
  constructor
  · rintro ⟨_, D, hd, rfl⟩
    rw [inter_eq_left.mpr (label_subset hd)]
    exact hd
  · intro h
    exact ⟨(cluster_nonempty h).ne_empty, A, h, inter_eq_left.mpr (label_subset h)⟩

theorem completionTrans {α : Type*} [DecidableEq α] (S H g G : Tree α)
    (sub : labels g ⊆ labels H) (first : restrictClusters H (labels g) = clusters g)
    (second : Completes S H G) : Completes S g G := by
  refine ⟨second.1, second.2.1, ?_⟩
  rw [← first]
  have eq := second.2.2
  ext A
  simp only [restrictClusters, mem_erase, mem_image]
  refine and_congr_right (fun ne => ?_)
  constructor
  · rintro ⟨B, hb, rfl⟩
    have e : B ∩ labels H ∩ labels g = B ∩ labels g := by
      rw [inter_assoc, inter_eq_right.mpr sub]
    refine ⟨B ∩ labels H, ?_, e⟩
    rw [← eq, restrictClusters, mem_erase]
    refine ⟨fun h => ne ?_, mem_image.mpr ⟨B, hb, rfl⟩⟩
    rw [← e, h, empty_inter]
  · rintro ⟨B, hb, rfl⟩
    rw [← eq, restrictClusters, mem_erase] at hb
    obtain ⟨C, hc, rfl⟩ := mem_image.mp hb.2
    exact ⟨C, hc, by rw [inter_assoc, inter_eq_right.mpr sub]⟩

end CompletionCosts
