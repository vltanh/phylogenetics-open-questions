module
public import CompletionCosts.Model

@[expose] public noncomputable section
namespace CompletionCosts

theorem labels_join {α : Type*} [DecidableEq α] (L R : Tree α) :
    labels (.join L R) = labels L ∪ labels R := by
  simp [labels, leafList]

theorem labels_leaf {α : Type*} [DecidableEq α] (a : α) : labels (.leaf a) = {a} := by
  simp [labels, leafList]

theorem labels_nonempty {α : Type*} [DecidableEq α] (T : Tree α) :
    (labels T).Nonempty := by
  induction T with
  | leaf a => exact ⟨a, by simp [labels_leaf]⟩
  | join L R ih _ =>
    rw [labels_join]
    exact ih.mono Finset.subset_union_left

theorem root_clade {α : Type*} [DecidableEq α] (T : Tree α) : labels T ∈ clusters T := by
  cases T <;> simp [clusters, labels_leaf]

theorem label_subset {α : Type*} [DecidableEq α] {T : Tree α} {C : Finset α}
    (h : C ∈ clusters T) : C ⊆ labels T := by
  induction T with
  | leaf a =>
    simp only [clusters, Finset.mem_singleton] at h
    rw [h, labels_leaf]
  | join L R left right =>
    rw [clusters, Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | hl | hr
    · exact Finset.Subset.refl _
    · rw [labels_join]
      exact (left hl).trans Finset.subset_union_left
    · rw [labels_join]
      exact (right hr).trans Finset.subset_union_right

theorem cluster_nonempty {α : Type*} [DecidableEq α] {T : Tree α} {C : Finset α}
    (h : C ∈ clusters T) : C.Nonempty := by
  induction T with
  | leaf a =>
    simp only [clusters, Finset.mem_singleton] at h
    exact h.symm ▸ Finset.singleton_nonempty a
  | join L R left right =>
    rw [clusters, Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | hl | hr
    · exact labels_nonempty _
    · exact left hl
    · exact right hr

theorem singleton_clade {α : Type*} [DecidableEq α] {T : Tree α} {a : α}
    (h : a ∈ labels T) : {a} ∈ clusters T := by
  induction T with
  | leaf b =>
    rw [labels_leaf, Finset.mem_singleton] at h
    simp [clusters, h]
  | join L R left right =>
    rw [labels_join, Finset.mem_union] at h
    rw [clusters]
    exact Finset.mem_insert_of_mem (Finset.mem_union.mpr (h.imp left right))

theorem laminar {α : Type*} [DecidableEq α] {T : Tree α} (nd : (leafList T).Nodup)
    {A B : Finset α} (ha : A ∈ clusters T) (hb : B ∈ clusters T) (meet : (A ∩ B).Nonempty) :
    A ⊆ B ∨ B ⊆ A := by
  induction T with
  | leaf x =>
    simp only [clusters, Finset.mem_singleton] at ha hb
    simp [ha, hb]
  | join L R left right =>
    have a := label_subset ha
    have b := label_subset hb
    rw [leafList, List.nodup_append'] at nd
    rw [clusters, Finset.mem_insert, Finset.mem_union] at ha hb
    obtain ⟨x, hx⟩ := meet
    obtain ⟨xa, xb⟩ := Finset.mem_inter.mp hx
    have disjoint : x ∈ labels L → x ∈ labels R → False :=
      fun hx hy => nd.2.2 (List.mem_toFinset.mp hx) (List.mem_toFinset.mp hy)
    rcases ha with rfl | al | ar
    · exact Or.inr b
    · rcases hb with rfl | bl | br
      · exact Or.inl a
      · exact left nd.1 al bl
      · exact (disjoint (label_subset al xa) (label_subset br xb)).elim
    · rcases hb with rfl | bl | br
      · exact Or.inl a
      · exact (disjoint (label_subset bl xb) (label_subset ar xa)).elim
      · exact right nd.2.1 ar br

end CompletionCosts
