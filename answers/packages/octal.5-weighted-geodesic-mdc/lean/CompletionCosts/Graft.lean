module
public import CompletionCosts.Basic

@[expose] public noncomputable section
namespace CompletionCosts
open Finset

section
variable {α : Type*} [DecidableEq α]

private structure Grafted (h H : Tree α) (x : α) (A : Finset α) : Prop where
  unique : (leafList H).Nodup
  leaves : labels H = insert x (labels h)
  source : ∀ D ∈ clusters H, D = {x} ∨ D.erase x ∈ clusters h
  action : ∀ B ∈ clusters h, (¬ A ⊂ B → B ∈ clusters H) ∧ (A ⊆ B → insert x B ∈ clusters H)

private lemma nd_join (l r : Tree α) :
    (leafList (.join l r)).Nodup ↔ (leafList l).Nodup ∧ (leafList r).Nodup ∧
      Disjoint (labels l) (labels r) := by
  simp [leafList, List.nodup_append', Finset.disjoint_left, labels, List.disjoint_left]

private lemma at_root (h : Tree α) (x : α) (fresh : x ∉ labels h) (nd : (leafList h).Nodup) :
    Grafted h (.join h (.leaf x)) x (labels h) := by
  have lab : labels (.join h (.leaf x)) = insert x (labels h) := by
    simp [labels_join, labels_leaf]
  refine ⟨?_, lab, ?_, ?_⟩
  · exact (nd_join _ _).mpr ⟨nd, by simp [leafList], by simp [labels_leaf, fresh]⟩
  · intro D hd
    rw [clusters, lab, clusters] at hd
    rcases mem_insert.mp hd with rfl | hd
    · right
      rw [erase_insert fresh]
      exact root_clade h
    rcases mem_union.mp hd with hd | hd
    · right
      rwa [erase_eq_of_notMem (fun hD => fresh (label_subset hd hD))]
    · exact Or.inl (mem_singleton.mp hd)
  · intro B hb
    rw [clusters, lab]
    refine ⟨fun _ => mem_insert_of_mem (mem_union_left _ hb), fun sub => ?_⟩
    rw [Subset.antisymm (label_subset hb) sub]
    exact mem_insert_self _ _

private lemma join_swap (l r : Tree α) :
    clusters (.join l r) = clusters (.join r l) := by
  rw [clusters, clusters, labels_join, labels_join, union_comm (labels l), union_comm (clusters l)]

private lemma graft_swap {l r L : Tree α} {x : α} {A : Finset α}
    (g : Grafted (.join l r) (.join L r) x A) :
    Grafted (.join r l) (.join r L) x A := by
  refine ⟨List.nodup_append_comm.mpr g.unique, ?_, ?_, ?_⟩
  · have h := g.leaves
    rw [labels_join, labels_join] at h ⊢
    rw [union_comm (labels r), union_comm (labels r) (labels l)]
    exact h
  · rw [join_swap r L, join_swap r l]
    exact g.source
  · rw [join_swap r L, join_swap r l]
    exact g.action

private lemma graft_left {l r L : Tree α} {x : α} {A : Finset α}
    (a : A ∈ clusters l) (g : Grafted l L x A)
    (nd : (leafList r).Nodup) (dis : Disjoint (labels l) (labels r))
    (fresh : x ∉ labels (.join l r)) :
    Grafted (.join l r) (.join L r) x A := by
  have lab : labels (.join L r) = insert x (labels (.join l r)) := by
    rw [labels_join, g.leaves, labels_join, insert_union]
  have outside : x ∉ labels r := fun h => fresh ((labels_join l r).symm ▸ mem_union_right _ h)
  refine ⟨?_, lab, ?_, ?_⟩
  · apply (nd_join L r).mpr
    rw [g.leaves]
    exact ⟨g.unique, nd, disjoint_insert_left.mpr ⟨outside, dis⟩⟩
  · intro D hd
    rw [clusters, lab] at hd
    rcases mem_insert.mp hd with rfl | hd
    · right
      rw [erase_insert fresh]
      exact root_clade _
    rw [clusters]
    rcases mem_union.mp hd with hd | hd
    · exact (g.source D hd).imp_right fun h => mem_insert_of_mem (mem_union_left _ h)
    · right
      rw [erase_eq_of_notMem (fun h => outside (label_subset hd h))]
      exact mem_insert_of_mem (mem_union_right _ hd)
  · intro B hb
    rw [clusters] at hb
    rw [clusters, lab]
    rcases mem_insert.mp hb with rfl | hb
    · refine ⟨?_, fun _ => mem_insert_self _ _⟩
      intro no
      apply (no ?_).elim
      obtain ⟨b, hr⟩ := labels_nonempty r
      rw [labels_join]
      exact ⟨(label_subset a).trans subset_union_left, fun h =>
        disjoint_left.mp dis (label_subset a (h (mem_union_right _ hr))) hr⟩
    rcases mem_union.mp hb with hb | hb
    · exact ⟨fun h => mem_insert_of_mem (mem_union_left _ ((g.action _ hb).1 h)),
        fun h => mem_insert_of_mem (mem_union_left _ ((g.action _ hb).2 h))⟩
    · refine ⟨fun _ => mem_insert_of_mem (mem_union_right _ hb), fun sub => ?_⟩
      obtain ⟨b, ha⟩ := cluster_nonempty a
      exact (disjoint_left.mp dis (label_subset a ha) (label_subset hb (sub ha))).elim

private lemma graft_exists (h : Tree α) (x : α) (A : Finset α) (fresh : x ∉ labels h)
    (atA : A ∈ clusters h) (nodup : (leafList h).Nodup) : ∃ H, Grafted h H x A := by
  induction h with
  | leaf b =>
    have eq : A = labels (.leaf b) := by simpa [clusters, labels_leaf] using atA
    rw [eq]
    exact ⟨_, at_root _ x fresh nodup⟩
  | join l r il ir =>
    obtain ⟨nl, nr, dis⟩ := (nd_join _ _).mp nodup
    rw [clusters] at atA
    rcases mem_insert.mp atA with eq | mem
    · rw [eq]
      exact ⟨_, at_root _ x fresh nodup⟩
    rcases mem_union.mp mem with a | a
    · have hl : x ∉ labels l := by rw [labels_join] at fresh; exact fun h => fresh (mem_union_left _ h)
      obtain ⟨L, g⟩ := il hl a nl
      exact ⟨_, graft_left a g nr dis fresh⟩
    · have hr : x ∉ labels r := by rw [labels_join] at fresh; exact fun h => fresh (mem_union_right _ h)
      obtain ⟨R, g⟩ := ir hr a nr
      have fr : x ∉ labels (.join r l) := by rwa [labels_join, union_comm, ← labels_join]
      exact ⟨_, graft_swap (graft_left a g nl dis.symm fr)⟩

private lemma Grafted.restriction {h H : Tree α} {x : α} {A : Finset α}
    (g : Grafted h H x A) (fresh : x ∉ labels h) : restrictClusters H (labels h) = clusters h := by
  have drop (D : Finset α) (hd : D ∈ clusters H) : D ∩ labels h = D.erase x := by
    have sub := label_subset hd
    rw [g.leaves] at sub
    ext i
    simp only [mem_inter, mem_erase]
    exact ⟨fun e => ⟨fun eq => fresh (eq ▸ e.2), e.1⟩, fun e =>
      ⟨e.2, (mem_insert.mp (sub e.2)).resolve_left e.1⟩⟩
  ext B
  rw [restrictClusters, mem_erase, mem_image]
  constructor
  · rintro ⟨ne, D, hd, rfl⟩
    rw [drop D hd] at ne ⊢
    rcases g.source _ hd with rfl | ok
    · simp at ne
    · exact ok
  · intro hb
    refine ⟨(cluster_nonempty hb).ne_empty, ?_⟩
    by_cases lt : A ⊂ B
    · have mem := (g.action B hb).2 lt.1
      exact ⟨_, mem, (drop _ mem).trans (erase_insert fun h => fresh (label_subset hb h))⟩
    · exact ⟨_, (g.action B hb).1 lt, inter_eq_left.mpr (label_subset hb)⟩

end

theorem graft {α : Type*} [DecidableEq α] (h : Tree α) (x : α) (A : Finset α)
    (fresh : x ∉ labels h) (atA : A ∈ clusters h) (nodup : (leafList h).Nodup) :
    ∃ H : Tree α, (leafList H).Nodup ∧ labels H = insert x (labels h) ∧
      restrictClusters H (labels h) = clusters h ∧
      ∀ B ∈ clusters h, (¬ A ⊂ B → B ∈ clusters H) ∧ (A ⊆ B → insert x B ∈ clusters H) := by
  obtain ⟨H, g⟩ := graft_exists h x A fresh atA nodup
  exact ⟨H, g.unique, g.leaves, g.restriction fresh, g.action⟩

end CompletionCosts
