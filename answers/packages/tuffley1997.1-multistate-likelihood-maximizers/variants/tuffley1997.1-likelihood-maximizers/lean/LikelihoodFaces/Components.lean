module

public import LikelihoodFaces.Defs

@[expose] public section

namespace LikelihoodFaces
noncomputable section
variable {V E : Type*} {r : ℕ} [Fintype E] [DecidableEq E]

theorem cutGraph_antitone (d : Data V E r) {C D : Finset E} (h : C ⊆ D) :
    cutGraph d D ≤ cutGraph d C := by
  rintro u v ⟨hne, e, he, hedge⟩
  exact ⟨hne, e, fun hc => he (h hc), hedge⟩

theorem valid_mono (d : Data V E r) {C D : Finset E}
    (h : C ⊆ D) (hv : Valid d C) : Valid d D := by
  intro u hu v hv' hreach
  exact hv u hu v hv' (hreach.mono (cutGraph_antitone d h))

theorem componentCount_mono (d : Data V E r) {C D : Finset E} (h : C ⊆ D) :
    componentCount d C ≤ componentCount d D := by
  classical
  let f := SimpleGraph.ConnectedComponent.map
    (SimpleGraph.Hom.ofLE (cutGraph_antitone d h))
  have him : (d.observed.image (cutGraph d D).connectedComponentMk).image f =
      d.observed.image (cutGraph d C).connectedComponentMk := by
    rw [Finset.image_image]
    rfl
  unfold componentCount
  rw [← him]
  exact Finset.card_image_le

theorem cutGraph_univ (d : Data V E r) : cutGraph d Finset.univ = ⊥ := by
  ext u v
  simp [cutGraph]

theorem valid_univ (d : Data V E r) : Valid d Finset.univ := by
  intro u hu v hv h
  rw [cutGraph_univ, SimpleGraph.reachable_bot] at h
  subst v
  rfl

theorem exists_valid_count (d : Data V E r) :
    ∃ m : ℕ, ∃ C : Finset E, Valid d C ∧ componentCount d C = m :=
  ⟨componentCount d Finset.univ, Finset.univ, valid_univ d, rfl⟩

noncomputable def minimumCount (d : Data V E r) : ℕ := by
  classical
  exact Nat.find (exists_valid_count d)

theorem minimumCount_attained (d : Data V E r) :
    ∃ C : Finset E, Valid d C ∧ componentCount d C = minimumCount d := by
  classical
  exact Nat.find_spec (exists_valid_count d)

theorem minimumCount_le (d : Data V E r) {C : Finset E} (h : Valid d C) :
    minimumCount d ≤ componentCount d C := by
  classical
  exact Nat.find_min' (exists_valid_count d) ⟨C, h, rfl⟩

end
end LikelihoodFaces
