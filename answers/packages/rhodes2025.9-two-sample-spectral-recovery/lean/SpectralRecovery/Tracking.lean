module

public import SpectralRecovery.Jumps

set_option autoImplicit false

@[expose] public section

namespace SpectralRecovery
noncomputable section
open scoped Classical

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

omit [Fintype ι] in
theorem separated_trackable (E : ι → ExpEdge)
    (hs : Function.Injective (fun i => (E i).rate)) : Trackable E := by
  refine ⟨fun _ _ _ h _ _ => hs h, ?_⟩
  intro i j u hr _ hd
  have he : i = j := hs hr
  subst j
  simp [ExpEdge.Active, hd]

theorem isolated_jump (E : ι → ExpEdge) (ht : Trackable E)
    (i : ι) (u : ℝ) (hi : (E i).Incident u) :
    spectrum E (E i).rate u = (E i).jump u := by
  unfold spectrum
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp
  intro j _ hj
  by_cases h : (E j).rate = (E i).rate
  · have hn : ¬(E j).Incident u := fun hm => hj (ht.1 j i u h hm hi)
    obtain ⟨hb,hd⟩ := not_or.mp hn
    simp [ExpEdge.jump, hb, hd]
  simp [h]

theorem some_jump (E : ι → ExpEdge) (ht : Trackable E) (r u : ℝ)
    (hz : spectrum E r u ≠ 0) :
    ∃ i, (E i).rate = r ∧ (E i).Incident u ∧ spectrum E r u = (E i).jump u := by
  by_contra! hn
  apply hz
  apply Finset.sum_eq_zero
  intro i _
  by_cases h : (E i).rate = r
  · subst r
    have hm : ¬(E i).Incident u := fun hx => hn i rfl hx (isolated_jump E ht i u hx)
    obtain ⟨hb,hd⟩ := not_or.mp hm
    simp [ExpEdge.jump, hb, hd]
  simp [h]

theorem birth_jump (e : ExpEdge) (h : e.Valid) :
    e.jump e.birth = e.amplitude := by
  have hd : e.death ≠ some e.birth := fun eq => (lt_irrefl _) (h.2.2 _ eq)
  simp [ExpEdge.jump, hd]

theorem death_jump (e : ExpEdge) (h : e.Valid) {u : ℝ} (hd : e.death = some u) :
    e.jump u = -e.amplitude := by
  simp [ExpEdge.jump, hd, (h.2.2 _ hd).ne]

theorem death_excludes_later (E : ι → ExpEdge) (F : κ → ExpEdge)
    (hE : ∀ i, (E i).Valid) (hF : ∀ j, (F j).Valid)
    (ht : Trackable E) (hs : Trackable F) (heq : spectrum E = spectrum F)
    (i : ι) (j : κ) (hr : (E i).rate = (F j).rate)
    (ha : (E i).amplitude = (F j).amplitude)
    {u : ℝ} (hd : (E i).death = some u) : ¬(F j).Active u := by
  have hneg : spectrum F (E i).rate u = -(E i).amplitude := by
    rw [← heq, isolated_jump E ht i u (Or.inr hd), death_jump _ (hE i) hd]
  obtain ⟨k,hk,hi,hj⟩ := some_jump F hs _ _ (hneg.trans_ne (neg_ne_zero.mpr (hE i).2.1.ne'))
  rw [hneg] at hj
  rcases hi with hb | hd'
  · rw [← hb, birth_jump _ (hF k)] at hj
    linarith [(hE i).2.1,(hF k).2.1]
  rw [death_jump _ (hF k) hd'] at hj
  exact hs.2 k j u (hk.trans hr) ((neg_inj.mp hj).symm.trans ha) hd'

theorem tracked_edge (E : ι → ExpEdge) (F : κ → ExpEdge)
    (hE : ∀ i, (E i).Valid) (hF : ∀ j, (F j).Valid)
    (ht : Trackable E) (hs : Trackable F) (heq : spectrum E = spectrum F)
    (i : ι) : ∃! j, E i = F j := by
  have hpos : spectrum F (E i).rate (E i).birth = (E i).amplitude := by
    rw [← heq, isolated_jump E ht i _ (Or.inl rfl), birth_jump _ (hE i)]
  obtain ⟨j,hr,hi,hj⟩ := some_jump F hs _ _ (hpos.trans_ne (hE i).2.1.ne')
  rw [hpos] at hj
  rcases hi with hb | hd
  · rw [← hb, birth_jump _ (hF j)] at hj
    have he : (E i).death = (F j).death := by
      have hl := fun u (h : (E i).death = some u) =>
        death_excludes_later E F hE hF ht hs heq i j hr.symm hj h
      have hu := fun u (h : (F j).death = some u) =>
        death_excludes_later F E hF hE hs ht heq.symm j i hr hj.symm h
      cases h : (E i).death <;> cases h' : (F j).death
      · rfl
      · exact (hu _ h' ⟨hb ▸ (hF j).2.2 _ h', by simp [h]⟩).elim
      · exact (hl _ h ⟨hb.symm ▸ (hE i).2.2 _ h, by simp [h']⟩).elim
      rename_i x y
      rcases lt_trichotomy x y with hlt | rfl | hgt
      · exact (hl _ h ⟨hb.symm ▸ (hE i).2.2 _ h, by simpa [h'] using hlt⟩).elim
      · rfl
      exact (hu _ h' ⟨hb ▸ (hF j).2.2 _ h', by simpa [h] using hgt⟩).elim
    refine ⟨j, ExpEdge.ext hr.symm hb.symm he hj, ?_⟩
    intro k hk
    apply hs.1 k j (E i).birth
    · rw [← hk, hr]
    · rw [← hk]
      exact Or.inl rfl
    exact Or.inl hb
  rw [death_jump _ (hF j) hd] at hj
  linarith [(hE i).2.1, (hF j).2.1]

/-- `thm:tracking` Locally separated rates and distinguishable overlapping edges identify all records. -/
theorem tracked_identification (E : ι → ExpEdge) (F : κ → ExpEdge)
    (hE : ∀ i, (E i).Valid) (hF : ∀ j, (F j).Valid)
    (ht : Trackable E) (hs : Trackable F) (heq : spectrum E = spectrum F) :
    (∀ i, ∃! j, E i = F j) ∧ (∀ j, ∃! i, F j = E i) := by
  exact ⟨tracked_edge E F hE hF ht hs heq, tracked_edge F E hF hE hs ht heq.symm⟩

end
end SpectralRecovery
