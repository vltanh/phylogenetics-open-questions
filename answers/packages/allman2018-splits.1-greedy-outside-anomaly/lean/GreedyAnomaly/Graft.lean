module

public import GreedyAnomaly.GraftModel

@[expose] public section
namespace GreedyAnomaly
variable {X Y : Type*}

private theorem mixed_agree {f : Y → X} {K : Finset (Set Y)}
    (hf : withinFibers f K) (A : Set X) (B : Set Y) (hb : B ∈ K) :
    agree B (f ⁻¹' A) := by
  obtain ⟨a, h⟩ := hf B hb
  by_cases ha : a ∈ A
  · left
    intro b ht
    exact (show f b ∈ A by rw [h b ht]; exact ha)
  right
  right
  apply Set.disjoint_left.mpr
  intro b ht he
  apply ha
  rwa [← h b ht]

theorem graft_hierarchy (f : Y → X) (K : Finset (Set Y)) (H : Finset (Set X))
    (hf : withinFibers f K) (hk : hierarchy K) (hh : hierarchy H) :
    hierarchy (graft f K H) := by
  classical
  intro A ha B hb
  simp only [graft, Finset.mem_union, Finset.mem_image] at ha hb
  rcases ha with ha | ⟨U, hu, rfl⟩ <;> rcases hb with hb | ⟨V, hv, rfl⟩
  · exact hk A ha B hb
  · exact mixed_agree hf V A ha
  · rcases mixed_agree hf U B hb with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h.symm)
  · rcases hh U hu V hv with h | h | h
    · exact Or.inl (Set.preimage_mono h)
    · exact Or.inr (Or.inl (Set.preimage_mono h))
    · right
      right
      exact Set.disjoint_left.mpr (fun _ h1 h2 => Set.disjoint_left.mp h h1 h2)

theorem outside_fibers (f : Y → X) (K : Finset (Set Y))
    (hs : Function.Surjective f) (hf : withinFibers f K)
    (A : Set X) (ha : multiple A) : f ⁻¹' A ∉ K := by
  obtain ⟨a, ha, b, hb, hne⟩ := ha
  obtain ⟨x, rfl⟩ := hs a
  obtain ⟨y, rfl⟩ := hs b
  intro h
  obtain ⟨c, hc⟩ := hf _ h
  exact hne ((hc x ha).trans (hc y hb).symm)

theorem graft_feature (f : Y → X) (K : Finset (Set Y)) (H : Finset (Set X))
    (hs : Function.Surjective f) (hf : withinFibers f K)
    (A : Set X) (ha : multiple A) : f ⁻¹' A ∈ graft f K H ↔ A ∈ H := by
  classical
  simp only [graft, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (h | ⟨B, hb, eq⟩)
    · exact (outside_fibers f K hs hf A ha h).elim
    · exact (Set.preimage_injective.mpr hs eq) ▸ hb
  · exact fun h => Or.inr ⟨A, h, rfl⟩

theorem graft_injective (f : Y → X) (K : Finset (Set Y)) (H J : Finset (Set X))
    (hs : Function.Surjective f) (hf : withinFibers f K)
    (hh : ∀ A ∈ H, multiple A) (hj : ∀ A ∈ J, multiple A)
    (he : graft f K H = graft f K J) : H = J := by
  apply Finset.ext
  intro A
  constructor
  · intro h
    apply (graft_feature f K J hs hf A (hh A h)).mp
    rw [← he]
    exact (graft_feature f K H hs hf A (hh A h)).mpr h
  · intro h
    apply (graft_feature f K H hs hf A (hj A h)).mp
    rw [he]
    exact (graft_feature f K J hs hf A (hj A h)).mpr h

theorem graft_size (f : Y → X) (K : Finset (Set Y)) (H : Finset (Set X))
    (hs : Function.Surjective f) (hf : withinFibers f K)
    (hh : ∀ A ∈ H, multiple A) :
    (graft f K H).card = K.card + H.card := by
  classical
  have hd : Disjoint K (H.image (Set.preimage f)) := by
    apply Finset.disjoint_left.mpr
    intro B hb hm
    obtain ⟨A, ha, rfl⟩ := Finset.mem_image.mp hm
    exact outside_fibers f K hs hf A (hh A ha) hb
  rw [graft, Finset.card_union_of_disjoint hd,
    Finset.card_image_of_injective H (Set.preimage_injective.mpr hs)]

end GreedyAnomaly
