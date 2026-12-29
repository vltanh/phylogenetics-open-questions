module

public import SpectralRecovery.Support

set_option autoImplicit false

@[expose] public section
namespace SpectralRecovery.Dated
noncomputable section
open scoped Classical

variable {E F : Type*} [Fintype E] [Fintype F] (G : Dated E) (H : Dated F)

theorem positive_birth (r t : ℝ) (h : 0 < spectrum H.records r t) :
    ∃ i, H.rate i = r ∧ H.birth i = t := by
  by_contra! hn
  apply h.not_ge
  apply Finset.sum_nonpos
  intro i _
  split
  · rename_i hi
    have hne : (H.records i).birth ≠ t := hn i hi
    unfold ExpEdge.jump
    rw [ite_eq_right hne]
    split <;> linarith [(H.record_valid i).2.1]
  exact le_refl _

theorem negative_death (r t : ℝ) (h : spectrum H.records r t < 0) :
    ∃ i, H.rate i = r ∧ H.death i = some t := by
  by_contra! hn
  apply h.not_ge
  apply Finset.sum_nonneg
  intro i _
  split
  · rename_i hi
    have hne : (H.records i).death ≠ some t := hn i hi
    unfold ExpEdge.jump
    rw [ite_eq_right hne]
    split <;> linarith [(H.record_valid i).2.1]
  exact le_refl _

theorem positive_tag (hg : Trackable G.records)
    (he : spectrum G.records = spectrum H.records) (i : E) :
    spectrum H.records (G.rate i) (G.birth i) = (G.records i).amplitude := by
  rw [←he]
  exact (isolated_jump G.records hg i _ (Or.inl rfl)).trans
    (birth_jump _ (G.record_valid i))

theorem negative_tag (hg : Trackable G.records)
    (he : spectrum G.records = spectrum H.records) (i : E) (t : ℝ) (ht : G.death i = some t) :
    spectrum H.records (G.rate i) t = -(G.records i).amplitude := by
  rw [←he]
  exact (isolated_jump G.records hg i _ (Or.inr ht)).trans
    (death_jump _ (G.record_valid i) ht)

/-- `lem:tags` A trackable profile needs at least one separate candidate birth per source edge. -/
theorem birth_embedding (hg : Trackable G.records) (he : spectrum G.records = spectrum H.records) :
    ∃ f : E ↪ F, ∀ i, H.rate (f i) = G.rate i ∧ H.birth (f i) = G.birth i := by
  choose f hf using fun i => H.positive_birth (G.rate i) (G.birth i)
    (by rw [G.positive_tag H hg he i]; exact (G.record_valid i).2.1)
  refine ⟨⟨f,?_⟩,hf⟩
  intro i j h
  apply hg.1 i j (G.birth i)
  · change G.rate i = G.rate j
    rw [← (hf i).1,h,(hf j).1]
  · exact Or.inl rfl
  left
  change G.birth j = G.birth i
  rw [← (hf i).2,h,(hf j).2]

theorem death_embedding (hg : Trackable G.records) (he : spectrum G.records = spectrum H.records) :
    ∃ g : E ↪ F, ∀ i, H.death (g i) = G.death i ∧
      (∀ t, G.death i = some t → H.rate (g i) = G.rate i) := by
  have h (i : E) : ∃ j, H.death j = G.death i ∧
      (∀ t, G.death i = some t → H.rate j = G.rate i) := by
    cases ht : G.death i with
    | none => exact ⟨H.stem,(H.terminal _).mpr rfl,by simp⟩
    | some t =>
        obtain ⟨j,hj,hj'⟩ := H.negative_death (G.rate i) t
          (by rw [G.negative_tag H hg he i t ht]; exact neg_neg_of_pos (G.record_valid i).2.1)
        exact ⟨j,hj',fun _ _ => hj⟩
  choose g hg' using h
  refine ⟨⟨g,?_⟩,hg'⟩
  intro i j eq
  have hd : G.death j = G.death i := by rw [←(hg' i).1,eq,(hg' j).1]
  cases ht : G.death i with
  | none => exact ((G.terminal _).mp ht).trans ((G.terminal _).mp (hd.trans ht)).symm
  | some t =>
      refine hg.1 i j t ?_ (.inr ht) (.inr (hd.trans ht))
      change G.rate i = G.rate j
      rw [← (hg' i).2 t ht,eq,(hg' j).2 t (hd.trans ht)]

theorem equal_maps (hg : Trackable G.records) (he : spectrum G.records = spectrum H.records)
    (hc : Fintype.card E = Fintype.card F) :
    ∃ f g : E ≃ F, (∀ i, H.rate (f i) = G.rate i ∧ H.birth (f i) = G.birth i) ∧
      (∀ i, H.death (g i) = G.death i ∧ (∀ t, G.death i = some t → H.rate (g i) = G.rate i)) := by
  obtain ⟨f,hf⟩ := G.birth_embedding H hg he
  obtain ⟨g,hg'⟩ := G.death_embedding H hg he
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card _).mpr ⟨f.injective,hc⟩),
    Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card _).mpr ⟨g.injective,hc⟩),
    hf,hg'⟩

theorem unique_incident (hg : Trackable G.records) (he : spectrum G.records = spectrum H.records)
    (hc : Fintype.card E = Fintype.card F) (i j : F) (t : ℝ)
    (hr : H.rate i = H.rate j) (hi : (H.records i).Incident t) (hj : (H.records j).Incident t) :
    i = j := by
  obtain ⟨f,g,hf,hg'⟩ := G.equal_maps H hg he hc
  have plus (x : F) (hx : H.birth x = t) :
      0 < spectrum H.records (H.rate x) t := by
    obtain ⟨u,rfl⟩ := f.surjective x
    rw [(hf u).1,←hx,(hf u).2,G.positive_tag H hg he]
    exact (G.record_valid u).2.1
  have minus (x : F) (hx : H.death x = some t) :
      spectrum H.records (H.rate x) t < 0 := by
    obtain ⟨u,rfl⟩ := g.surjective x
    have h := (hg' u).1.symm.trans hx
    rw [(hg' u).2 _ h,G.negative_tag H hg he _ _ h]
    exact neg_neg_of_pos (G.record_valid u).2.1
  rcases hi with hi | hi <;> rcases hj with hj | hj
  · obtain ⟨u,rfl⟩ := f.surjective i
    obtain ⟨v,rfl⟩ := f.surjective j
    apply congrArg f
    rw [(hf u).1,(hf v).1] at hr
    exact hg.1 _ _ t hr (.inl ((hf u).2.symm.trans hi)) (.inl ((hf v).2.symm.trans hj))
  · have h := plus i hi
    rw [hr] at h
    exact (h.asymm (minus j hj)).elim
  · have h := minus i hi
    rw [hr] at h
    exact (h.asymm (plus j hj)).elim
  obtain ⟨u,rfl⟩ := g.surjective i
  obtain ⟨v,rfl⟩ := g.surjective j
  have hu := (hg' u).1.symm.trans hi
  have hv := (hg' v).1.symm.trans hj
  apply congrArg g
  rw [(hg' u).2 t hu,(hg' v).2 t hv] at hr
  exact hg.1 _ _ t hr (.inr hu) (.inr hv)

theorem unmatched_jump (hg : Trackable G.records) (he : spectrum G.records = spectrum H.records)
    (hc : Fintype.card E = Fintype.card F) (i : F) (t : ℝ) (hi : (H.records i).Incident t) :
    spectrum H.records (H.rate i) t = (H.records i).jump t := by
  rw [spectrum,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · exact ite_eq_left rfl
  intro j _ hne
  split
  · rename_i hj
    have hn : ¬(H.records j).Incident t := fun h => hne (G.unique_incident H hg he hc j i t hj h hi)
    obtain ⟨h₁,h₂⟩ := not_or.mp hn
    simp [ExpEdge.jump,h₁,h₂]
  exact rfl

end
end SpectralRecovery.Dated
