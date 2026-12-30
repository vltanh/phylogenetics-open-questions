module

public import QfmExact.Defs

@[expose] public section

namespace QfmExact

open Finset

variable {t : Tree} {L R p : Rooted} {A B C D X : Side} {d : ℕ}

abbrev Rooted.taxa (p : Rooted) : Side := p.leaves.toFinset

@[simp] theorem Rooted.fork_taxa (L R : Rooted) :
    (Rooted.fork L R).taxa = L.taxa ∪ R.taxa := by simp [Rooted.taxa, Rooted.leaves]

@[simp] theorem Rooted.leaf_taxa (i : ℕ) :
    (Rooted.leaf i).taxa = {i} := by simp [Rooted.taxa,Rooted.leaves]

theorem Rooted.nonempty (p : Rooted) : p.taxa.Nonempty := by
  induction p <;> simp_all

theorem Rooted.present (p : Rooted) : p.taxa ∈ p.clades := by
  cases p <;> simp [Rooted.clades,Rooted.taxa,Rooted.leaves]

theorem Rooted.members (hc : C ∈ p.clades) : C.Nonempty ∧ C ⊆ p.taxa := by
  induction p with
  | leaf => simp [Rooted.clades] at hc; simp [hc]
  | fork L R ih jh =>
    change C ∈ insert (Rooted.fork L R).taxa (L.clades ∪ R.clades) at hc
    rcases mem_insert.mp hc with rfl|h
    · exact ⟨Rooted.nonempty _,Subset.rfl⟩
    rw [Rooted.fork_taxa]
    rcases mem_union.mp h with h|h
    · exact ⟨(ih h).1, Subset.trans (ih h).2 subset_union_left⟩
    · exact ⟨(jh h).1, Subset.trans (jh h).2 subset_union_right⟩

theorem Rooted.singles (h : d ∈ p.taxa) : {d} ∈ p.clades := by
  induction p with
  | leaf => simpa [Rooted.clades] using h
  | fork L R ih jh =>
    rw [Rooted.fork_taxa,mem_union] at h
    exact mem_insert_of_mem (mem_union.mpr (h.imp ih jh))

theorem Rooted.sep (hd : (Rooted.fork L R).leaves.Nodup) :
    L.leaves.Nodup ∧ R.leaves.Nodup ∧ Disjoint L.taxa R.taxa := by
  rw [Rooted.leaves,List.nodup_append] at hd
  exact ⟨hd.1,hd.2.1,disjoint_left.mpr fun _ i j =>
    hd.2.2 _ (List.mem_toFinset.mp i) _ (List.mem_toFinset.mp j) rfl⟩

theorem Rooted.laminar (hd : p.leaves.Nodup) (ha : A ∈ p.clades) (hb : B ∈ p.clades) :
    A ⊆ B ∨ B ⊆ A ∨ Disjoint A B := by
  induction p with
  | leaf => simp [Rooted.clades] at ha hb; simp [ha,hb]
  | fork L R ih jh =>
    obtain ⟨nd,ne,dis⟩ := Rooted.sep hd
    change A ∈ insert (Rooted.fork L R).taxa (L.clades ∪ R.clades) at ha
    change B ∈ insert (Rooted.fork L R).taxa (L.clades ∪ R.clades) at hb
    rcases mem_insert.mp ha with e|ha
    · subst A; exact .inr (.inl (Rooted.members (p := .fork L R) hb).2)
    rcases mem_insert.mp hb with e|hb
    · subst B; exact .inl (Rooted.members (p := .fork L R) (mem_insert_of_mem ha)).2
    rcases mem_union.mp ha with a|a <;> rcases mem_union.mp hb with b|b
    · exact ih nd a b
    · exact .inr (.inr (dis.mono (Rooted.members a).2 (Rooted.members b).2))
    · exact .inr (.inr (dis.symm.mono (Rooted.members a).2 (Rooted.members b).2))
    · exact jh ne a b

theorem Tree.names (t : Tree) : t.taxa = insert t.anchor t.root.taxa := by
  simp [Tree.taxa,Rooted.taxa]

theorem Tree.fresh (t : Tree) : t.anchor ∉ t.root.taxa :=
  fun h => (List.nodup_cons.mp t.distinct).1 (List.mem_toFinset.mp h)

theorem Tree.cladeSub (hc : C ∈ t.root.clades) : C ⊆ t.taxa := by
  rw [t.names]
  exact Subset.trans (Rooted.members hc).2 (subset_insert _ _)

theorem Tree.cases (hc : C ∈ t.splits) :
    ∃ K ∈ t.root.clades, C = K ∨ C = t.taxa \ K := by
  rcases mem_union.mp hc with h|h
  · exact ⟨C,h,.inl rfl⟩
  obtain ⟨K,hK,e⟩ := mem_image.mp h
  exact ⟨K,hK,.inr e.symm⟩

theorem Tree.cladeSplit (hc : C ∈ t.root.clades) : C ∈ t.splits :=
  mem_union_left _ hc

theorem Tree.reverse (hc : C ∈ t.splits) : t.taxa \ C ∈ t.splits := by
  obtain ⟨K,hk,e|e⟩ := Tree.cases hc
  · rw [e]
    exact mem_union_right _ (mem_image_of_mem _ hk)
  rw [e,Finset.sdiff_sdiff_eq_self (Tree.cladeSub hk)]
  exact Tree.cladeSplit hk

theorem Tree.bounds (hc : C ∈ t.splits) : C.Nonempty ∧ C ⊂ t.taxa := by
  obtain ⟨K,hk,rfl|rfl⟩ := Tree.cases hc
  · refine ⟨(Rooted.members hk).1, Tree.cladeSub hk, ?_⟩
    intro s
    exact t.fresh ((Rooted.members hk).2 (s (by simp [t.names])))
  obtain ⟨i,hi⟩ := (Rooted.members hk).1
  refine ⟨⟨t.anchor,mem_sdiff.mpr ⟨by simp [t.names],
    fun h => t.fresh ((Rooted.members hk).2 h)⟩⟩,sdiff_subset,?_⟩
  intro h
  exact (mem_sdiff.mp (h (Tree.cladeSub hk hi))).2 hi

theorem Tree.single (h : d ∈ t.taxa) : {d} ∈ t.splits := by
  rw [t.names] at h
  rcases mem_insert.mp h with rfl|h
  · have e : t.taxa \ t.root.taxa = {t.anchor} := by
      rw [t.names]
      ext i
      by_cases hi : i = t.anchor
      · simp [hi,t.fresh]
      · simp [hi]
    rw [← e]
    exact Tree.reverse (Tree.cladeSplit t.root.present)
  exact Tree.cladeSplit (Rooted.singles h)

theorem Tree.compat (ha : A ∈ t.splits) (hb : B ∈ t.splits) :
    A ⊆ B ∨ B ⊆ A ∨ A ⊆ t.taxa \ B ∨ t.taxa \ B ⊆ A := by
  obtain ⟨C,hC,rfl|rfl⟩ := Tree.cases ha <;>
    obtain ⟨D,hD,rfl|rfl⟩ := Tree.cases hb
  all_goals
    have h := Rooted.laminar (List.nodup_cons.mp t.distinct).2 hC hD
    have a := Tree.cladeSub hC
    have b := Tree.cladeSub hD
    rw [Finset.disjoint_left] at h
    simp only [Finset.subset_iff,mem_sdiff] at *
    grind

theorem Tree.edgeExists (t : Tree) (size : 4 ≤ t.taxa.card) :
    ∃ C ∈ t.splits, 2 ≤ C.card ∧ 2 ≤ (t.taxa \ C).card := by
  have h : 3 ≤ t.root.taxa.card := by
    rw [t.names,card_insert_of_notMem t.fresh] at size
    omega
  suffices ∀ p : Rooted, p.leaves.Nodup → 2 ≤ p.taxa.card →
      ∃ B ∈ p.clades, B.card = 2 by
    obtain ⟨C,hc,e⟩ := this _ (List.nodup_cons.mp t.distinct).2 (by omega)
    exact ⟨C, Tree.cladeSplit hc, by omega, by
      rw [card_sdiff_of_subset (Tree.cladeSub hc)]; omega⟩
  intro p nd hp
  induction p with
  | leaf => simp at hp
  | fork L R ih jh =>
    obtain ⟨hl,hr,dis⟩ := Rooted.sep nd
    by_cases le : 2 ≤ L.taxa.card
    · obtain ⟨B,hb,e⟩ := ih hl le
      exact ⟨B,mem_insert_of_mem (mem_union_left _ hb),e⟩
    by_cases re : 2 ≤ R.taxa.card
    · obtain ⟨B,hb,e⟩ := jh hr re
      exact ⟨B,mem_insert_of_mem (mem_union_right _ hb),e⟩
    refine ⟨_,Rooted.present _,?_⟩
    rw [Rooted.fork_taxa,card_union_of_disjoint dis] at hp ⊢
    omega

end QfmExact
