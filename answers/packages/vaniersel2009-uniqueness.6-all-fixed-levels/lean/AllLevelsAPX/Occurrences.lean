module

public import AllLevelsAPX.Links

@[expose] public section

noncomputable section
namespace AllLevelsAPX
open Finset
open scoped Classical BigOperators

variable {k m j h t v i : ℕ} {a : Triple} {D : Digraph} {extra : Bool}

theorem occurrence_cover {T : Finset Triple} {s : Finset ℕ} {n : ℕ}
    (f : ℕ → Finset Triple)
    (active : ∀ x ∈ T, touches x t → ∃ i ∈ s, x ∈ f i)
    (bound : ∀ i ∈ s, (f i).card ≤ n) :
    occurrence T t ≤ s.card * n := by
  refine le_trans (card_le_card ?_) (card_biUnion_le_card_mul s f n bound)
  intro x hx
  obtain ⟨h, ht⟩ := mem_filter.mp hx
  exact mem_biUnion.mpr (active x h (by exact (of_decide_eq_true ht : _ = _ ∨ _ = _ ∨ _ = _)))

theorem cell_touches (p : a ∈ cell k D extra true i) (ht : touches a t) :
    t = masterX i ∨ t = masterZ i ∨ t = vertex (arcAt D.A i).1 ∨
    t = vertex (arcAt D.A i).2 ∨ ∃ j, t = privateTaxon i j := by
  rcases mem_insert.mp p with rfl | hp
  · simp only [data, comparison, anchor, ite_true, touches_query] at ht
    tauto
  · exact local_touches hp ht

theorem unique_cell {b : Triple} (nv : ∀ v, t ≠ vertex v)
    (pa : a ∈ cell k D extra true i) (ta : touches a t)
    (pb : b ∈ cell k D extra true j) (tb : touches b t) : i = j := by
  have hv (z : ℕ) := nv z
  have ha := cell_touches pa ta
  have hb := cell_touches pb tb
  simp only [hv, false_or] at ha hb
  rcases ha with h | h | ⟨s, h⟩ <;> rcases hb with g | g | ⟨l, g⟩
  all_goals first
    | exact (private_label_injective (h.symm.trans g)).1
    | simp only [masterX, masterZ, privateTaxon] at h g; omega

theorem cell_bound_vertex (k v : ℕ) (extra : Bool) (ok : D.valid) :
    occurrence (cells k D extra true) (vertex v) ≤ sourceDegree D v * (packetSize k extra+1) := by
  change _ ≤ incident D.A v * _
  rw [← incident_card]
  apply occurrence_cover (cell k D extra true)
  · intro a ha ht
    obtain ⟨i, hi, hp⟩ := mem_biUnion.mp ha
    refine ⟨i, mem_filter.mpr ⟨hi, ?_⟩, hp⟩
    have := cell_touches hp ht
    simp only [vertex, masterX, masterZ, privateTaxon] at this
    rcases this with h | h | h | h | ⟨s, h⟩ <;> omega
  · intro i hi
    exact le_of_eq (cell_card ok (mem_range.mp (mem_filter.mp hi).1))

theorem cell_bound_other (k : ℕ) (extra : Bool) (ok : D.valid) (nv : ∀ v, t ≠ vertex v) :
    occurrence (cells k D extra true) t ≤ packetSize k extra + 1 := by
  let s := (range D.A.length).filter fun i => ∃ a ∈ cell k D extra true i, touches a t
  have small : s.card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨a, p, q⟩ := (mem_filter.mp hi).2
    obtain ⟨b, r, s⟩ := (mem_filter.mp hj).2
    exact unique_cell nv p q r s
  refine le_trans (b := s.card * (packetSize k extra + 1)) ?_ (by
    simpa using Nat.mul_le_mul_right (packetSize k extra + 1) small)
  apply occurrence_cover (cell k D extra true)
  · intro a ha ht
    obtain ⟨i, hi, hp⟩ := mem_biUnion.mp ha
    exact ⟨i, mem_filter.mpr ⟨hi, a, hp, ht⟩, hp⟩
  · exact fun i hi => le_of_eq (cell_card ok (mem_range.mp (mem_filter.mp hi).1))

theorem no_vertex_in_plug (p : a ∈ plug k m j h) : ¬ touches a (vertex v) := by
  intro ht
  have := plug_touches p ht
  simp only [masterX, masterZ, vertex, privateTaxon] at this
  rcases this with h|h|h|h|⟨_,h⟩ <;> omega

theorem plug_index (p : a ∈ plug k m j h) (ht : touches a t)
    (pub : t = masterX i ∨ t = masterZ i) :
    (arcAt (links m) j).1 = i ∨ (arcAt (links m) j).2 = i := by
  have := plug_touches p ht
  simp only [masterX, masterZ, privateTaxon] at this pub
  rcases this with h|h|h|h|⟨_,h⟩ <;> omega

theorem junction_public (k m : ℕ) (pub : t = masterX i ∨ t = masterZ i) :
    occurrence (junctions k m) t ≤ 40 * linkSize k := by
  have bound := Nat.mul_le_mul_right (5 * linkSize k) (link_degree m i)
  rw [← incident_card] at bound
  refine le_trans ?_ (le_trans bound (by omega))
  apply occurrence_cover (junction k m)
  · intro a ha ht
    obtain ⟨j, hj, hp⟩ := mem_biUnion.mp ha
    obtain ⟨_, _, hq⟩ := mem_biUnion.mp hp
    exact ⟨j, mem_filter.mpr ⟨hj, plug_index hq ht pub⟩, hp⟩
  · exact fun j hj => le_of_eq (junction_card (mem_range.mp (mem_filter.mp hj).1))

theorem junction_private (k m : ℕ) (notPub : ¬∃ i, t = masterX i ∨ t = masterZ i) :
    occurrence (junctions k m) t ≤ 40 * linkSize k := by
  let s := (range (links m).length).filter fun j => ∃ a ∈ junction k m j, touches a t
  have key (j : ℕ) (hj : j ∈ s) : ∃ g c, g < 5 ∧ t = privateTaxon (m + 5*j + g) c := by
    obtain ⟨a, ha, ht⟩ := (mem_filter.mp hj).2
    obtain ⟨g, hg, hp⟩ := mem_biUnion.mp ha
    obtain hx | hz | hz | hx | ⟨c, hc⟩ := plug_touches hp ht
    · exact False.elim (notPub ⟨_, Or.inl hx⟩)
    · exact False.elim (notPub ⟨_, Or.inr hz⟩)
    · exact False.elim (notPub ⟨_, Or.inr hz⟩)
    · exact False.elim (notPub ⟨_, Or.inl hx⟩)
    · exact ⟨g, c, mem_range.mp hg, hc⟩
  have small : s.card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨_, _, hg, ht⟩ := key i hi
    obtain ⟨_, _, hh, hu⟩ := key j hj
    have := (private_label_injective (ht.symm.trans hu)).1
    omega
  have bound := Nat.mul_le_mul_right (5 * linkSize k) small
  refine le_trans ?_ (le_trans bound (by omega))
  apply occurrence_cover (junction k m)
  · intro a ha ht
    obtain ⟨j, hj, hp⟩ := mem_biUnion.mp ha
    exact ⟨j, mem_filter.mpr ⟨hj, a, hp, ht⟩, hp⟩
  · exact fun j hj => le_of_eq (junction_card (mem_range.mp (mem_filter.mp hj).1))

theorem direct_occurrence (k : ℕ) (D : Digraph) (ok : D.valid)
    (Δ : ℕ) (deg : ∀ v, sourceDegree D v ≤ Δ) (t : ℕ) :
    occurrence (direct k D) t ≤ max Δ 1 * (packetSize k false + 1) := by
  by_cases h : ∃ v, t = vertex v
  · obtain ⟨v, rfl⟩ := h
    exact (cell_bound_vertex k v false ok).trans
      (Nat.mul_le_mul_right _ ((deg v).trans (le_max_left _ _)))
  · exact (cell_bound_other k false ok (not_exists.mp h)).trans
      (show packetSize k false + 1 ≤ max Δ 1 * (packetSize k false + 1) by
        simp)

theorem bounded_occurrence (k : ℕ) (_hk : 1 ≤ k) (D : Digraph) (ok : D.valid)
    (Δ : ℕ) (deg : ∀ v, sourceDegree D v ≤ Δ) (t : ℕ) :
    occurrence (observations k D true) t ≤ max (Δ*(localSize k+1))
      (localSize k+1+40*linkSize k) := by
  rw [observations_parts, ite_eq_left (by decide)]
  have combine : occurrence (cells k D true true ∪ junctions k D.A.length) t ≤
      occurrence (cells k D true true) t + occurrence (junctions k D.A.length) t := by
    unfold occurrence
    rw [filter_union]
    exact card_union_le _ _
  refine combine.trans ?_
  by_cases h : ∃ v, t = vertex v
  · obtain ⟨v, rfl⟩ := h
    have hz : occurrence (junctions k D.A.length) (vertex v) = 0 := by
      apply card_eq_zero.mpr
      apply eq_empty_of_forall_notMem
      intro a ha
      obtain ⟨ha, ht⟩ := mem_filter.mp ha
      obtain ⟨_, _, hj⟩ := mem_biUnion.mp ha
      obtain ⟨_, _, hp⟩ := mem_biUnion.mp hj
      exact no_vertex_in_plug hp (v := v) (by exact (of_decide_eq_true ht : _ = _ ∨ _ = _ ∨ _ = _))
    rw [hz, add_zero]
    apply le_max_of_le_left
    exact (cell_bound_vertex k v true ok).trans (Nat.mul_le_mul_right _ (deg v))
  · apply le_max_of_le_right
    apply Nat.add_le_add (cell_bound_other k true ok (not_exists.mp h))
    by_cases pub : ∃ i, t = masterX i ∨ t = masterZ i
    · exact junction_public _ _ pub.choose_spec
    · exact junction_private _ _ pub

end AllLevelsAPX
