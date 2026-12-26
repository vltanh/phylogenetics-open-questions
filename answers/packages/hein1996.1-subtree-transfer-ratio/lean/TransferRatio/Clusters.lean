module
public import TransferRatio.Defs
@[expose] public noncomputable section
namespace TransferRatio
open Finset
open scoped Classical
variable {n x y : ℕ} {t u : Tree} {p q : Forest} {a b c v w : Block}


@[simp] theorem leaf_labels (x : ℕ) : (Tree.leaf x).labels = {x} := by
  simp [Tree.labels, Tree.leaves]

@[simp] theorem fork_labels (t u : Tree) : (Tree.fork t u).labels = t.labels ∪ u.labels := by
  simp [Tree.labels, Tree.leaves]

@[simp] theorem mark_labels (t : Tree) (n : ℕ) : (t.mark n).labels = insert n t.labels := by
  simp [Tree.mark, union_comm]

theorem at_root (t : Tree) : t.labels ∈ t.clusters := by
  cases t <;> simp [Tree.clusters]

theorem at_leaf (h : x ∈ t.labels) : ({x} : Block) ∈ t.clusters := by
  induction t with
  | leaf => simpa [Tree.clusters] using h
  | fork l r i j =>
    rw [fork_labels,mem_union] at h
    exact mem_insert_of_mem (mem_union.mpr (h.imp i j))

theorem below (i : a ∈ t.clusters) : a ⊆ t.labels := by
  induction t with
  | leaf x =>
    rw [Tree.clusters,mem_singleton] at i
    rw [i,leaf_labels]
  | fork l r f g =>
    rw [fork_labels]
    rw [Tree.clusters,mem_insert,mem_union] at i
    rcases i with rfl|h|h
    · exact Subset.refl _
    · exact (f h).trans subset_union_left
    · exact (g h).trans subset_union_right

theorem Tree.nonempty (t : Tree) : t.labels.Nonempty := by
  induction t with
  | leaf => simp
  | fork l r i _ => rw [fork_labels]; exact i.mono subset_union_left

theorem occupied (i : a ∈ t.clusters) : a.Nonempty := by
  induction t with
  | leaf x => simp [Tree.clusters] at i; simp [i]
  | fork l r f g =>
    rw [Tree.clusters,mem_insert,mem_union] at i
    rcases i with rfl|h|h
    · exact l.nonempty.mono subset_union_left
    · exact f h
    · exact g h

theorem split_tree (h : (Tree.fork t u).leaves.Nodup) :
    t.leaves.Nodup ∧ u.leaves.Nodup ∧ Disjoint t.labels u.labels := by
  rw [Tree.leaves,List.nodup_append] at h
  exact ⟨h.1,h.2.1,disjoint_left.mpr fun _ a b =>
    h.2.2 _ (List.mem_toFinset.mp a) _ (List.mem_toFinset.mp b) rfl⟩

theorem nested (h : t.leaves.Nodup) (i : a ∈ t.clusters) (j : b ∈ t.clusters) :
    a ⊆ b ∨ b ⊆ a ∨ Disjoint a b := by
  induction t with
  | leaf x =>
    rw [Tree.clusters,mem_singleton] at i j
    exact Or.inl (i.trans j.symm).subset
  | fork l r f g =>
    obtain ⟨x,y,z⟩ := split_tree h
    have s := below i
    have t := below j
    rw [fork_labels] at s t
    rw [Tree.clusters,mem_insert,mem_union] at i j
    rcases i with rfl|i
    · exact .inr (.inl t)
    rcases j with rfl|j
    · exact .inl s
    rcases i with i|i <;> rcases j with j|j
    · exact f x i j
    · exact .inr (.inr (z.mono (below i) (below j)))
    · exact .inr (.inr (z.symm.mono (below i) (below j)))
    · exact g y i j

theorem overlap (e : (a ∩ b).Nonempty) : ¬ Disjoint a b := by
  obtain ⟨x,i⟩ := e
  exact fun h => disjoint_left.mp h (mem_inter.mp i).1 (mem_inter.mp i).2

theorem span_or_cover (h : t.leaves.Nodup) (i : v ∈ t.clusters) (e : (v ∩ b).Nonempty) :
    InSpan t b v ∨ b ⊆ v := by
  by_cases k : b ⊆ v
  · exact .inr k
  refine .inl ⟨i,e,?_⟩
  intro d j f
  rcases nested h i j with l|l|l
  · exact l
  · exact (k (f.trans l)).elim
  exact (overlap e (l.mono_right f)).elim

theorem marker_clusters :
    v ∈ (t.mark n).clusters ↔ v = insert n t.labels ∨ v ∈ t.clusters ∨ v = {n} := by
  simp [Tree.mark,Tree.clusters, union_comm t.labels, or_comm]

theorem IsAF.sub (h : IsAF t u p) (i : b ∈ p) : b ⊆ t.labels := by
  rw [← h.2.1]
  exact fun _ j => mem_biUnion.mpr ⟨b,i,j⟩

theorem Tree.onTaxa.fresh (h : t.onTaxa n) : n ∉ t.labels := by simp [h.2]

theorem IsAF.ok (h : IsAF t u p) (i : b ∈ p) : b.Nonempty := (h.2.2.1 b i).1

theorem IsAF.ne (h : IsAF t u p) : p.Nonempty := by
  have s := t.nonempty
  rw [← h.2.1] at s
  obtain ⟨x,a⟩ := s
  obtain ⟨b,i,_⟩ := mem_biUnion.mp a
  exact ⟨_,i⟩

theorem IsAF.symm (h : IsAF t u p) : IsAF u t p :=
  ⟨h.1.symm,h.2.1.trans h.1,fun _ i => ⟨h.ok i,(h.2.2.1 _ i).2.symm⟩,by
    intro b i c j ne
    obtain ⟨l,s,z⟩ := h.2.2.2 _ i _ j ne
    exact ⟨l,z,s⟩⟩

end TransferRatio
