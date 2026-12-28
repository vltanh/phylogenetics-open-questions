import OptimalRemoval.Search

namespace OptimalRemoval
variable {α β : Type*} [DecidableEq α] [DecidableEq β]

theorem mem_best (F : Finset (Finset α)) (score : Finset α → ℚ) (D : Finset α) :
    D ∈ best F score ↔ D ∈ F ∧ ∀ E ∈ F, score E ≤ score D := by
  classical
  simp [best]

theorem best_nonempty (F : Finset (Finset α)) (score : Finset α → ℚ)
    (hF : F.Nonempty) : (best F score).Nonempty := by
  classical
  obtain ⟨D, hD, hmax⟩ := Finset.exists_max_image F score hF
  exact ⟨D, (mem_best F score D).mpr ⟨hD, hmax⟩⟩

theorem best_preserves_optimality (M : Model α β) (U : Finset α) (k : ℕ)
    (score : Finset α → ℚ) (D : Finset α)
    (hD : D ∈ best (candidates M U k ∅ ∅) score) :
    D.card = k ∧ Feasible M U D ∧
      ∀ E ∈ candidates M U k ∅ ∅, score E ≤ score D := by
  rcases (mem_best _ score D).mp hD with ⟨hm, hb⟩
  rcases (mem_candidates D).mp hm with ⟨_, hk, hf, _, _⟩
  exact ⟨hk, hf, hb⟩

theorem marginal_le_count (F : Finset (Finset α)) (x : α) :
    marginal F x ≤ F.card := by
  classical
  unfold marginal
  exact Finset.card_filter_le _ _

theorem marginal_union (F G : Finset (Finset α)) (h : Disjoint F G) (x : α) :
    marginal (F ∪ G) x = marginal F x + marginal G x := by
  classical
  unfold marginal
  rw [Finset.filter_union, Finset.card_union_of_disjoint]
  exact h.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)

theorem transversal_card (k : ℕ) (f : Fin k → Fin 3) :
    (transversal k f).card = k := by
  have hinj : Function.Injective (fun i : Fin k => (i, f i)) := by
    intro i j h
    exact congrArg Prod.fst h
  unfold transversal
  rw [Finset.card_image_of_injective _ hinj]
  simp

theorem transversal_injective (k : ℕ) : Function.Injective (transversal k) := by
  intro f g h
  funext i
  have hi : (i, f i) ∈ transversal k g := by
    rw [← h]
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hi
  have hji : j = i := congrArg Prod.fst hj
  subst j
  exact (congrArg Prod.snd hj).symm

theorem sharp_count (k : ℕ) : (sharpFamily k).card = 3 ^ k := by
  unfold sharpFamily
  rw [Finset.card_image_of_injective _ (transversal_injective k)]
  simp

theorem blocks_lower_bound (k : ℕ) (D : Finset (Fin k × Fin 3))
    (hD : HitsBlocks k D) : k ≤ D.card := by
  classical
  let f : Fin k → Fin 3 := fun i => Classical.choose (hD i)
  have hs : transversal k f ⊆ D := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact Classical.choose_spec (hD i)
  have := Finset.card_le_card hs
  simpa [transversal_card] using this

theorem blocks_optimal_iff (k : ℕ) (D : Finset (Fin k × Fin 3)) :
    D ∈ sharpFamily k ↔ HitsBlocks k D ∧ D.card = k := by
  classical
  constructor
  · intro h
    obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp h
    refine ⟨?_, transversal_card k f⟩
    intro i
    exact ⟨f i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
  · rintro ⟨hD, hk⟩
    let f : Fin k → Fin 3 := fun i => Classical.choose (hD i)
    have hs : transversal k f ⊆ D := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact Classical.choose_spec (hD i)
    have heq : transversal k f = D :=
      Finset.eq_of_subset_of_card_le hs (by simp [transversal_card, hk])
    exact Finset.mem_image.mpr ⟨f, Finset.mem_univ _, heq⟩

end OptimalRemoval
