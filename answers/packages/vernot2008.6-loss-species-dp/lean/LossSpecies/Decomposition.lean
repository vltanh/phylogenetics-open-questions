import LossSpecies.TreeFacts

set_option autoImplicit false

namespace LossSpecies

open Finset Relation

noncomputable def occupiedChildren (S : Tree) (u : Fin S.size) (D : Taxa) : Finset (Fin S.size) :=
  (S.child u).filter fun c => ¬ Disjoint (desc S c) D

private noncomputable def childIndex (S : Tree) (u : Fin S.size) (i : Fin (speciesParts S u).length) :
    Fin (S.child u).toList.length := Fin.cast (by simp [speciesParts]) i

private noncomputable def childAt (S : Tree) (u : Fin S.size) (i : Fin (speciesParts S u).length) :
    Fin S.size := (S.child u).toList.get (childIndex S u i)

private theorem childAt_inj (S : Tree) (u : Fin S.size) : Function.Injective (childAt S u) := by
  intro i j eq
  have hit := (Finset.nodup_toList (S.child u)).get_inj_iff.mp eq
  exact Fin.ext (congrArg (fun k : Fin (S.child u).toList.length => k.val) hit)

private theorem childAt_surj (S : Tree) (u : Fin S.size) (c : Fin S.size) (hc : c ∈ S.child u) :
    ∃ i, childAt S u i = c := by
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp (Finset.mem_toList.mpr hc)
  exact ⟨Fin.cast (by simp [speciesParts]) i, by simpa [childAt, childIndex] using hi⟩

private theorem childAt_mem (S : Tree) (u : Fin S.size) (i : Fin (speciesParts S u).length) :
    childAt S u i ∈ S.child u := Finset.mem_toList.mp (List.get_mem _ _)

private theorem part_at (S : Tree) (u : Fin S.size) (i : Fin (speciesParts S u).length) :
    (speciesParts S u).get i = desc S (childAt S u i) := by
  change ((S.child u).toList.map (desc S))[i.val] = desc S (childAt S u i)
  rw [List.getElem_map]
  rfl

theorem occ_card (S : Tree) (u : Fin S.size) (D : Taxa) :
    (occ (speciesParts S u) D).card = (occupiedChildren S u D).card := by
  classical
  unfold occ
  rw [Finset.card_image_of_injective _ Fin.val_injective]
  apply Finset.card_nbij (childAt S u)
  · intro i hi
    exact Finset.mem_filter.mpr ⟨childAt_mem S u i, by simpa only [part_at] using (Finset.mem_filter.mp hi).2⟩
  · exact (childAt_inj S u).injOn
  · intro c hc
    obtain ⟨i, rfl⟩ := childAt_surj S u c (Finset.mem_filter.mp hc).1
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, by simpa only [part_at] using (Finset.mem_filter.mp hc).2⟩, rfl⟩

private theorem hit_nonempty {S : Tree} {D : Taxa} {u : Fin S.size}
    (shape : Shape S) (internal : (S.child u).Nonempty) (nonempty : D.Nonempty)
    (inside : D ⊆ desc S u) : (occupiedChildren S u D).Nonempty := by
  obtain ⟨a, ha⟩ := nonempty
  obtain ⟨c, hc, contains⟩ := covered_by_child shape internal (inside ha)
  exact ⟨c, Finset.mem_filter.mpr ⟨hc, fun disj => Finset.disjoint_left.mp disj contains ha⟩⟩

private theorem one_occupied {S : Tree} {X D : Taxa} {u : Fin S.size}
    (species : SpeciesOn S X) (internal : (S.child u).Nonempty) (nonempty : D.Nonempty)
    (inside : D ⊆ desc S u) :
    (occupiedChildren S u D).card = 1 ↔ ∃ c ∈ S.child u, D ⊆ desc S c := by
  classical
  rw [Finset.card_eq_one]
  constructor
  · rintro ⟨c, eq⟩
    have hit : c ∈ occupiedChildren S u D := eq.symm ▸ Finset.mem_singleton_self c
    refine ⟨c, (Finset.mem_filter.mp hit).1, ?_⟩
    intro a ha
    obtain ⟨k, hk, hka⟩ := covered_by_child species.1 internal (inside ha)
    have mem : k ∈ occupiedChildren S u D :=
      Finset.mem_filter.mpr ⟨hk, fun disj => Finset.disjoint_left.mp disj hka ha⟩
    rw [eq, Finset.mem_singleton] at mem
    exact mem ▸ hka
  · rintro ⟨c, hc, covers⟩
    refine ⟨c, ?_⟩
    ext k
    rw [Finset.mem_singleton]
    constructor
    · intro hk
      by_contra ne
      have hit := Finset.mem_filter.mp hk
      exact hit.2 ((disjoint_child_desc species hit.1 hc ne).mono_right covers)
    · rintro rfl
      obtain ⟨a, ha⟩ := nonempty
      exact Finset.mem_filter.mpr ⟨hc, fun disj => Finset.disjoint_left.mp disj (covers ha) ha⟩

/-- Child-occupancy counts identify the LCA of each nonempty species support. -/
theorem local_map_iff {S : Tree} {X D : Taxa} (species : SpeciesOn S X) (nonempty : D.Nonempty)
    {u : Fin S.size} (internal : (S.child u).Nonempty) :
    LocalMap (desc S u) (speciesParts S u) D ↔ Maps S D u := by
  unfold LocalMap Maps
  rw [occ_card]
  constructor
  · rintro ⟨inside, many⟩
    refine ⟨inside, fun c hc covers => ?_⟩
    have one := (one_occupied species internal nonempty inside).mpr ⟨c,hc,covers⟩
    omega
  · rintro ⟨inside, lowest⟩
    refine ⟨inside, ?_⟩
    have positive := Finset.card_pos.mpr (hit_nonempty species.1 internal nonempty inside)
    by_contra! less
    have one : (occupiedChildren S u D).card = 1 := by omega
    obtain ⟨c,hc,covers⟩ := (one_occupied species internal nonempty inside).mp one
    exact lowest c hc covers

private theorem below_iff_one_occupied {S : Tree} {X D : Taxa} (species : SpeciesOn S X)
    (nonempty : D.Nonempty) {u b : Fin S.size} (internal : (S.child u).Nonempty)
    (maps : Maps S D b) (inside : D ⊆ desc S u) :
    StrictAnc S u b ↔ (occ (speciesParts S u) D).card = 1 := by
  rw [occ_card, one_occupied species internal nonempty inside]
  constructor
  · intro below
    obtain ⟨c, hc, rest⟩ := TransGen.head'_iff.mp below
    exact ⟨c,hc,maps.1.trans (desc_mono rest)⟩
  · rintro ⟨c,hc,cover⟩
    exact TransGen.head' hc (maps_lowest species nonempty cover maps)

private theorem parent_above_iff {S : Tree} {X P D : Taxa} (species : SpeciesOn S X)
    (nonempty : D.Nonempty) (sub : D ⊆ P) {a u : Fin S.size} (maps : Maps S P a)
    (inside : D ⊆ desc S u) : StrictAnc S a u ↔ ¬ P ⊆ desc S u := by
  constructor
  · intro above covers
    exact no_reverse species.1 above (maps_lowest species (nonempty.mono sub) covers maps)
  · intro outside
    rcases cover_comparable species nonempty (sub.trans maps.1) inside with h | h
    · rcases anc_or_strict h with eq | strict
      · exact False.elim (outside (eq.symm ▸ maps.1))
      · exact strict
    · exact False.elim (outside (maps.1.trans (desc_mono h)))

private theorem skipped_iff {G S : Tree} {X : Taxa} (hg : GeneOn G X) (hs : SpeciesOn S X)
    {u : Fin S.size} (internal : (S.child u).Nonempty) (v : Fin G.size) :
    (∃ p, Edge G p v ∧ ∃ a b,
      Maps S (desc G p) a ∧ Maps S (desc G v) b ∧ StrictAnc S a u ∧ StrictAnc S u b) ↔
    (desc G v ⊆ desc S u ∧ (occ (speciesParts S u) (desc G v)).card = 1 ∧
      ∃ p, Edge G p v ∧ ¬ desc G p ⊆ desc S u) := by
  have nonempty := descendant_label hg.1 v
  constructor
  · rintro ⟨p, hp, a, b, ma, mb, above, below⟩
    have inside := mb.1.trans (desc_mono (strict_anc below))
    have sub := desc_mono (strict_anc (strict_edge hp))
    exact ⟨inside, (below_iff_one_occupied hs nonempty internal mb inside).mp below,
      p, hp, (parent_above_iff hs nonempty sub ma inside).mp above⟩
  · rintro ⟨inside, single, p, hp, outside⟩
    have present (k : Fin G.size) : desc G k ⊆ desc S S.root := by
      rw [hs.2.1]
      exact (desc_mono (hg.1.1 k).1).trans hg.2.1
    obtain ⟨a, ma⟩ := maps_exists hs.1 (present p)
    obtain ⟨b, mb⟩ := maps_exists hs.1 (present v)
    exact ⟨p,hp,a,b,ma,mb,
      (parent_above_iff hs nonempty (desc_mono (strict_anc (strict_edge hp))) ma inside).mpr outside,
      (below_iff_one_occupied hs nonempty internal mb inside).mpr single⟩

/-- The direct lineage and endpoint score equals the sum over local species partitions. -/
theorem localDecomposition {X : Taxa} {G S : Tree}
    (hg : GeneOn G X) (hs : SpeciesOn S X) :
    sourceLoss G S =
      ∑ u : Fin S.size,
        if (S.child u).Nonempty then localLoss G (desc S u) (speciesParts S u) else 0 := by
  classical
  unfold sourceLoss
  apply Finset.sum_congr rfl
  intro u _
  by_cases internal : (S.child u).Nonempty
  · simp only [ite_eq_left internal, sourceAt, localLoss]
    congr 1
    · congr 1
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact skipped_iff hg hs internal v
    · congr 1
      funext v
      apply propext
      exact (local_map_iff hs (descendant_label hg.1 v) internal).symm
  · simp [internal]

/-- Summing families preserves the exact species-partition decomposition. -/
theorem totalDecomposition {X : Taxa} {genes : List Tree} {S : Tree}
    (hg : ∀ G ∈ genes, GeneOn G X) (hs : SpeciesOn S X) :
    totalSource genes S = ∑ u : Fin S.size,
      if (S.child u).Nonempty then totalLocal genes (desc S u) (speciesParts S u) else 0 := by
  induction genes with
  | nil =>
    simp only [totalSource, totalLocal, List.map_nil, List.sum_nil, ite_self, Finset.sum_const_zero]
  | cons G genes ih =>
    have rest := ih (fun g mem => hg g (List.mem_cons_of_mem G mem))
    change sourceLoss G S + totalSource genes S = _
    rw [localDecomposition (hg G List.mem_cons_self) hs, rest, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro u _
    by_cases internal : (S.child u).Nonempty <;> simp [internal, totalLocal]

end LossSpecies
