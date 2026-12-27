module
public import CompletionCosts.Lineage

@[expose] public noncomputable section
namespace CompletionCosts

private lemma all_lineages {α : Type*} [DecidableEq α] (T : Tree α) (C : Finset α)
    (sub : labels T ⊆ C) : lineageCount T C = 1 := by
  classical
  unfold lineageCount
  rw [Finset.card_eq_one]
  refine ⟨labels T, Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, ?_⟩⟩
  · exact Finset.mem_filter.mpr ⟨root_clade T, sub,
      fun B hb l _ => Finset.Subset.antisymm (label_subset hb) l⟩
  · intro A ha
    obtain ⟨clade, _, top⟩ := Finset.mem_filter.mp ha
    exact (top (labels T) (root_clade T) (label_subset clade) sub).symm

private lemma label_disjoint {α : Type*} [DecidableEq α] {L R : Tree α}
    (nd : (leafList (.join L R)).Nodup) : Disjoint (labels L) (labels R) := by
  rw [leafList, List.nodup_append'] at nd
  exact Finset.disjoint_left.mpr fun _ hl hr =>
    nd.2.2 (List.mem_toFinset.mp hl) (List.mem_toFinset.mp hr)

private lemma clades_disjoint {α : Type*} [DecidableEq α] {L R : Tree α}
    (dis : Disjoint (labels L) (labels R)) : Disjoint (clusters L) (clusters R) := by
  apply Finset.disjoint_left.mpr
  intro A ha hb
  obtain ⟨x, hx⟩ := cluster_nonempty ha
  exact Finset.disjoint_left.mp dis (label_subset ha hx) (label_subset hb hx)

private lemma branch_lineages {α : Type*} [DecidableEq α] (L R : Tree α)
    (dis : Disjoint (labels L) (labels R)) (C : Finset α)
    (miss : ¬ labels (.join L R) ⊆ C) :
    lineageCount (.join L R) C = lineageCount L C + lineageCount R C := by
  classical
  let top := fun (T : Tree α) (A : Finset α) => A ⊆ C ∧
    ∀ B ∈ clusters T, A ⊆ B → B ⊆ C → B = A
  have restrict (T U : Tree α) (children : clusters (.join L R) =
      insert (labels (.join L R)) (clusters T ∪ clusters U))
      (apart : Disjoint (labels T) (labels U)) :
      (clusters T).filter (top (.join L R)) = (clusters T).filter (top T) := by
    apply Finset.filter_congr
    intro A ha
    constructor
    · rintro ⟨sub, maximal⟩
      refine ⟨sub, fun B hb => maximal B ?_⟩
      rw [children]
      exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hb)
    · rintro ⟨sub, maximal⟩
      refine ⟨sub, ?_⟩
      intro B hb ab bc
      rw [children, Finset.mem_insert, Finset.mem_union] at hb
      rcases hb with rfl | ht | hu
      · exact (miss bc).elim
      · exact maximal B ht ab bc
      · obtain ⟨x, hx⟩ := cluster_nonempty ha
        exact (Finset.disjoint_left.mp apart (label_subset ha hx)
          (label_subset hu (ab hx))).elim
  let select := fun D : Finset (Finset α) => D.filter (top (.join L R))
  change (select (clusters (.join L R))).card =
    ((clusters L).filter (top L)).card + ((clusters R).filter (top R)).card
  have no : ¬ top (.join L R) (labels (.join L R)) := fun h => miss h.1
  rw [clusters]
  unfold select
  rw [Finset.filter_insert, ite_eq_right no, Finset.filter_union,
    restrict L R (by rw [clusters]) dis,
    restrict R L (by rw [clusters, Finset.union_comm]) dis.symm]
  exact Finset.card_union_of_disjoint
    ((clades_disjoint dis).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))

private lemma count_all {α : Type*} [DecidableEq α] (T : Tree α)
    (C : Finset α) (nd : (leafList T).Nodup) :
    lineageCount T C + ((clusters T).filter fun A => A ⊆ C ∧ 2 ≤ A.card).card =
      (C ∩ labels T).card := by
  induction T with
  | leaf a =>
    by_cases h : a ∈ C
    · have sub : labels (.leaf a) ⊆ C := by simp [labels_leaf, h]
      rw [all_lineages _ _ sub, Finset.inter_eq_right.mpr sub]
      simp [labels_leaf, clusters]
    · simp [lineageCount, clusters, labels_leaf, h, Finset.inter_singleton_of_notMem]
  | join L R left right =>
    have dis := label_disjoint nd
    rw [leafList, List.nodup_append] at nd
    specialize left nd.1
    specialize right nd.2.1
    have total : (labels (.join L R)).card = (labels L).card + (labels R).card := by
      rw [labels_join, Finset.card_union_of_disjoint dis]
    have large : 2 ≤ (labels (.join L R)).card := by
      have := Finset.card_pos.mpr (labels_nonempty L)
      have := Finset.card_pos.mpr (labels_nonempty R)
      omega
    have split : (C ∩ labels (.join L R)).card =
        (C ∩ labels L).card + (C ∩ labels R).card := by
      rw [labels_join, Finset.inter_union_distrib_left]
      exact Finset.card_union_of_disjoint
        (dis.mono Finset.inter_subset_right Finset.inter_subset_right)
    let internal (A : Finset α) := A ⊆ C ∧ 2 ≤ A.card
    have sum : ((clusters L).filter internal ∪ (clusters R).filter internal).card =
        ((clusters L).filter internal).card + ((clusters R).filter internal).card :=
      Finset.card_union_of_disjoint
        ((clades_disjoint dis).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    change lineageCount (.join L R) C + ((clusters (.join L R)).filter internal).card = _
    rw [clusters, Finset.filter_insert, Finset.filter_union, split]
    by_cases h : labels (.join L R) ⊆ C
    · have absent : labels (.join L R) ∉
          (clusters L).filter internal ∪ (clusters R).filter internal := by
        intro member
        have l := Finset.card_pos.mpr (labels_nonempty L)
        have r := Finset.card_pos.mpr (labels_nonempty R)
        rcases Finset.mem_union.mp member with hl | hr
        · have := Finset.card_le_card (label_subset (Finset.mem_filter.mp hl).1)
          omega
        · have := Finset.card_le_card (label_subset (Finset.mem_filter.mp hr).1)
          omega
      rw [ite_eq_left (show internal (labels (.join L R)) from ⟨h, large⟩),
        Finset.card_insert_of_notMem absent, sum, all_lineages _ _ h]
      rw [labels_join, Finset.union_subset_iff] at h
      rw [all_lineages L C h.1] at left
      rw [all_lineages R C h.2] at right
      unfold internal
      omega
    · rw [ite_eq_right (show ¬ internal (labels (.join L R)) from fun u => h u.1),
        sum, branch_lineages L R dis C h]
      unfold internal
      omega

theorem lineageIdentity {α : Type*} [DecidableEq α] (g : Tree α) (C : Finset α)
    (nd : (leafList g).Nodup) (sub : C ⊆ labels g) :
    lineageCount g C + ((clusters g).filter fun A => A ⊆ C ∧ 2 ≤ A.card).card = C.card := by
  rw [count_all g C nd, Finset.inter_eq_left.mpr sub]

theorem splitSidesCard {α : Type*} [DecidableEq α] (g : Tree α) (nd : (leafList g).Nodup) :
    (splitSides g).card = (labels g).card - 2 := by
  let D := (clusters g).filter fun A => A ⊆ labels g ∧ 2 ≤ A.card
  have size : 1 + D.card = (labels g).card := by
    have eq := lineageIdentity g (labels g) nd (Finset.Subset.refl _)
    rw [all_lineages g _ (Finset.Subset.refl _)] at eq
    exact eq
  have eq : splitSides g = D.erase (labels g) := by
    ext A
    simp only [splitSides, D, Finset.mem_filter, Finset.mem_erase]
    exact ⟨fun h => ⟨h.2.2, h.1, label_subset h.1, h.2.1⟩,
      fun h => ⟨h.2.1, h.2.2.2, h.1⟩⟩
  rw [eq]
  by_cases large : 2 ≤ (labels g).card
  · have mem : labels g ∈ D :=
      Finset.mem_filter.mpr ⟨root_clade g, Finset.Subset.refl _, large⟩
    rw [Finset.card_erase_of_mem mem]
    omega
  · have h : (D.erase (labels g)).card ≤ D.card := Finset.card_erase_le
    omega

end CompletionCosts
