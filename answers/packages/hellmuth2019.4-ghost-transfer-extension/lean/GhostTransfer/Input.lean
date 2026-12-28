module

public import GhostTransfer.Defs

set_option autoImplicit false

@[expose] public section

namespace GhostTransfer
noncomputable section
open scoped Classical
open Finset
variable {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
variable (I : Input V S)

omit [Fintype S] [DecidableEq S] in
theorem vrefl (u : V) : (VReach I) u u := Relation.ReflTransGen.refl

omit [Fintype S] [DecidableEq S] in
/-- `lem:leaf` Every gene vertex has a vertically descended gene leaf. -/
theorem vertical_leaf (u : V) : ∃ v, I.event v = .leaf ∧ (VReach I) u v := by
  have aux : ∀ n, ∀ u : V, I.height u = n →
      ∃ v, I.event v = .leaf ∧ (VReach I) u v := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro u hu
      by_cases hl : I.event u = .leaf
      · exact ⟨u, hl, (vrefl I) u⟩
      · obtain ⟨v, hv, hp, hc⟩ := I.vertical_child u hl
        have hvn : I.height v < n := by
          rw [← hu, ← hp]
          exact I.child_height v hv
        obtain ⟨w, hw, hpath⟩ := ih (I.height v) hvn v rfl
        exact ⟨w, hw, (Relation.ReflTransGen.single ⟨hv, hp, hc⟩).trans hpath⟩
  exact aux (I.height u) u rfl

omit [Fintype S] [DecidableEq S] in
theorem ghostLeaf_spec (t : (Transfer I)) :
    I.event ((ghostLeaf I) t) = .leaf ∧ (VReach I) (I.parent t.val) ((ghostLeaf I) t) := by
  unfold ghostLeaf
  rw [dite_eq_left (vertical_leaf I _)]
  exact Classical.choose_spec (vertical_leaf I _)

omit [Fintype S] in
theorem copies_card (s : S) : Fintype.card ((Copies I) s) = (multiplicity I) s := by
  simp [Copies, multiplicity, Fintype.card_subtype]

omit [Fintype S] in
theorem multiplicity_positive (s : S) : 0 < (multiplicity I) s := by
  obtain ⟨v, hv, hs⟩ := I.species_surjective s
  apply Finset.card_pos.mpr
  exact ⟨Sum.inl ⟨v, hv⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩⟩

omit [Fintype S] in
theorem single_multiplicity (s : S) (h : ¬ 2 ≤ (multiplicity I) s) :
    (multiplicity I) s = 1 := by
  have := (multiplicity_positive I) s
  omega

omit [Fintype S] [DecidableEq S] in
theorem support_nonempty (u : V) : ∃ s, (Support I) u s := by
  obtain ⟨v, hv, hp⟩ := (vertical_leaf I) u
  exact ⟨I.species v, v, hv, hp, rfl⟩

theorem observed_species_count (H : (Observed I)) : 2 ≤ Fintype.card S := by
  obtain ⟨v, hv⟩ := H.nonzero
  obtain ⟨s, hs⟩ := (support_nonempty I) (I.parent v)
  obtain ⟨t, ht⟩ := (support_nonempty I) v
  have hst : s ≠ t := by
    intro he
    exact H.transfer v hv s ⟨hs, he.symm ▸ ht⟩
  have hsub : ({s, t} : Finset S) ⊆ univ := Finset.subset_univ _
  simpa [hst] using Finset.card_le_card hsub

omit [Fintype S] [DecidableEq S] in
theorem support_leaf (v : (Leaf I)) : (Support I) v.val (I.species v.val) :=
  ⟨v.val, v.property, (vrefl I) v.val, rfl⟩

omit [Fintype S] [DecidableEq S] in
theorem support_mono {u v : V} (h : (VReach I) u v) {s : S}
    (hs : (Support I) v s) : (Support I) u s := by
  obtain ⟨w, hw, hp, hl⟩ := hs
  exact ⟨w, hw, h.trans hp, hl⟩

omit [Fintype S] [DecidableEq S] in
theorem spec_children_vertical {u v : V} (hu : I.event u = .speciation)
    (hp : I.parent v = u) : I.crossed v = false := by
  cases h : I.crossed v with
  | false => rfl
  | true =>
    have ht := I.transfer_source v h
    rw [hp, hu] at ht
    contradiction

omit [Fintype S] [DecidableEq S] in
theorem leaf_ne_root (v : (Leaf I)) : v.val ≠ I.root := by
  intro h
  exact I.root_internal (h ▸ v.property)

omit [Fintype S] [DecidableEq S] in
theorem vreache_depth {u v : V} (h : (VReach I) u v) : I.depth u ≤ I.depth v := by
  induction h with
  | refl => exact le_rfl
  | @tail v w hp he ih =>
    exact ih.trans (Nat.le_of_lt (he.2.1 ▸ I.parent_depth w he.1))

end
end GhostTransfer
