module

public import Mathlib

@[expose] public section

namespace AstralHierarchy

/-- A literal rooted full binary tree. Valid leaf-labelled trees additionally have
    distinct leaf labels; the maximality lemma below needs no such extra hypothesis. -/
inductive Tree (α : Type*) where
  | leaf : α → Tree α
  | fork : Tree α → Tree α → Tree α

variable {α : Type*} [DecidableEq α]

def leaves : Tree α → Finset α
  | .leaf a => {a}
  | .fork l r => leaves l ∪ leaves r

/-- Every vertex contributes its descendant leaf set, including the root and leaves. -/
def clusters : Tree α → Finset (Finset α)
  | .leaf a => {{a}}
  | .fork l r => insert (leaves l ∪ leaves r) (clusters l ∪ clusters r)

def Laminar (A B : Finset α) : Prop := Disjoint A B ∨ A ⊆ B ∨ B ⊆ A

def Valid : Tree α → Prop
  | .leaf _ => True
  | .fork l r => Valid l ∧ Valid r ∧ Disjoint (leaves l) (leaves r)

theorem leaves_nonempty (t : Tree α) : (leaves t).Nonempty := by
  induction t with
  | leaf a => exact Finset.singleton_nonempty a
  | fork l r ihl ihr =>
    obtain ⟨a, ha⟩ := ihl
    exact ⟨a, Finset.mem_union_left _ ha⟩

theorem leaves_mem_clusters (t : Tree α) : leaves t ∈ clusters t := by
  cases t <;> simp [leaves, clusters]

theorem left_cluster {l r : Tree α} {B : Finset α}
    (hB : B ∈ clusters l) : B ∈ clusters (.fork l r) := by
  exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hB)

theorem right_cluster {l r : Tree α} {B : Finset α}
    (hB : B ∈ clusters r) : B ∈ clusters (.fork l r) := by
  exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hB)

/-- A full binary hierarchy is maximal among laminar families of nonempty
    subsets of its leaf set. This is proved by descent into its actual children. -/
theorem cluster_of_laminar (t : Tree α) (A : Finset α)
    (hne : A.Nonempty) (hsub : A ⊆ leaves t)
    (hlam : ∀ B ∈ clusters t, Laminar A B) : A ∈ clusters t := by
  induction t generalizing A with
  | leaf a =>
    obtain ⟨b, hb⟩ := hne
    have hba : b = a := Finset.mem_singleton.mp (hsub hb)
    have ha : a ∈ A := hba ▸ hb
    have heq : A = {a} := Finset.Subset.antisymm hsub
      (Finset.singleton_subset_iff.mpr ha)
    simp [heq, clusters]
  | fork l r ihl ihr =>
    by_cases hal : A ⊆ leaves l
    · exact left_cluster (ihl A hne hal
        (fun B hB => hlam B (left_cluster hB)))
    · by_cases har : A ⊆ leaves r
      · exact right_cluster (ihr A hne har
          (fun B hB => hlam B (right_cluster hB)))
      · have hnl : ¬ Disjoint A (leaves l) := by
          intro hd
          apply har
          intro a ha
          rcases Finset.mem_union.mp (hsub ha) with hl | hr
          · exact False.elim (Finset.disjoint_left.mp hd ha hl)
          · exact hr
        have hnr : ¬ Disjoint A (leaves r) := by
          intro hd
          apply hal
          intro a ha
          rcases Finset.mem_union.mp (hsub ha) with hl | hr
          · exact hl
          · exact False.elim (Finset.disjoint_left.mp hd ha hr)
        have hla : leaves l ⊆ A := by
          rcases hlam (leaves l) (left_cluster (leaves_mem_clusters l)) with hd | h | h
          · exact False.elim (hnl hd)
          · exact False.elim (hal h)
          · exact h
        have hra : leaves r ⊆ A := by
          rcases hlam (leaves r) (right_cluster (leaves_mem_clusters r)) with hd | h | h
          · exact False.elim (hnr hd)
          · exact False.elim (har h)
          · exact h
        have heq : A = leaves l ∪ leaves r :=
          Finset.Subset.antisymm hsub (Finset.union_subset hla hra)
        simp [heq, clusters]

/-- If an allowed-split binary tree omits a cluster, it has an actual cluster
    incompatible with it. No optimality or quartet-score premise is assumed. -/
theorem forced_crossing (t : Tree α) (A : Finset α)
    (allowed : Finset (Finset α)) (hne : A.Nonempty)
    (hsub : A ⊆ leaves t)
    (hallowed : ∀ B ∈ clusters t, B ∈ allowed)
    (hmissing : A ∉ allowed) :
    ∃ B ∈ clusters t, ¬ Laminar A B := by
  classical
  by_contra h
  push_neg at h
  exact hmissing (hallowed A (cluster_of_laminar t A hne hsub h))

theorem cluster_subset_leaves (t : Tree α) {A : Finset α}
    (hA : A ∈ clusters t) : A ⊆ leaves t := by
  induction t with
  | leaf a =>
    have heq : A = {a} := Finset.mem_singleton.mp hA
    simpa [heq, leaves]
  | fork l r ihl ihr =>
    simp only [clusters, Finset.mem_insert, Finset.mem_union] at hA
    rcases hA with hA | hA | hA
    · simpa [hA, leaves]
    · exact Finset.Subset.trans (ihl hA) Finset.subset_union_left
    · exact Finset.Subset.trans (ihr hA) Finset.subset_union_right

theorem cluster_nonempty (t : Tree α) {A : Finset α}
    (hA : A ∈ clusters t) : A.Nonempty := by
  induction t with
  | leaf a =>
    have heq : A = {a} := Finset.mem_singleton.mp hA
    simp [heq]
  | fork l r ihl ihr =>
    simp only [clusters, Finset.mem_insert, Finset.mem_union] at hA
    rcases hA with hA | hA | hA
    · rw [hA]
      exact leaves_nonempty (.fork l r)
    · exact ihl hA
    · exact ihr hA

theorem clusters_laminar (t : Tree α) (ht : Valid t)
    {A B : Finset α} (hA : A ∈ clusters t) (hB : B ∈ clusters t) :
    Laminar A B := by
  induction t with
  | leaf a =>
    have ha : A = {a} := Finset.mem_singleton.mp hA
    have hb : B = {a} := Finset.mem_singleton.mp hB
    exact Or.inr (Or.inl (by simp [ha, hb]))
  | fork l r ihl ihr =>
    have hAsub := cluster_subset_leaves (.fork l r) hA
    have hBsub := cluster_subset_leaves (.fork l r) hB
    rcases ht with ⟨hl, hr, hd⟩
    simp only [clusters, Finset.mem_insert, Finset.mem_union] at hA hB
    rcases hA with ha | ha | ha
    · exact Or.inr (Or.inr (by simpa [ha, leaves] using hBsub))
    · rcases hB with hb | hb | hb
      · exact Or.inr (Or.inl (by simpa [hb, leaves] using hAsub))
      · exact ihl hl ha hb
      · exact Or.inl (hd.mono (cluster_subset_leaves l ha)
          (cluster_subset_leaves r hb))
    · rcases hB with hb | hb | hb
      · exact Or.inr (Or.inl (by simpa [hb, leaves] using hAsub))
      · exact Or.inl (hd.symm.mono (cluster_subset_leaves r ha)
          (cluster_subset_leaves l hb))
      · exact ihr hr ha hb

def Separates (A : Finset α) (a b c d : α) : Prop :=
  a ∈ A ∧ b ∈ A ∧ c ∉ A ∧ d ∉ A

/-- Quartets of the unrooted tree obtained by attaching an outgroup at the root.
    An outgroup label is simply absent from all rooted clusters. -/
def Displays (t : Tree α) (a b c d : α) : Prop :=
  ∃ A ∈ clusters t, Separates A a b c d ∨ Separates A c d a b

theorem crossed_separations {A B : Finset α} {a b c d : α}
    (ha : Separates A a b c d ∨ Separates A c d a b)
    (hb : Separates B a c b d ∨ Separates B b d a c) :
    ¬ Laminar A B := by
  intro h
  rcases ha with ha | ha <;> rcases hb with hb | hb <;>
    rcases h with h | h | h
  all_goals
    simp only [Separates, Finset.disjoint_left, Finset.subset_iff] at *
    aesop

/-- A valid binary tree cannot display two different resolutions of a quartet. -/
theorem displays_exclusive (t : Tree α) (ht : Valid t) {a b c d : α}
    (h₀ : Displays t a b c d) : ¬ Displays t a c b d := by
  rintro ⟨B, hB, hb⟩
  obtain ⟨A, hA, ha⟩ := h₀
  exact crossed_separations ha hb (clusters_laminar t ht hA hB)

theorem clusters_subset_of_displays (t u : Tree α) (hu : Valid u)
    (hsame : leaves t = leaves u) (r : α) (hroot : r ∉ leaves u)
    (hdisplay : ∀ a b c d, Displays t a b c d → Displays u a b c d) :
    clusters t ⊆ clusters u := by
  classical
  intro A hA
  by_contra hmissing
  have hAsub : A ⊆ leaves u := by
    simpa [hsame] using cluster_subset_leaves t hA
  obtain ⟨B, hB, hcross⟩ := forced_crossing u A (clusters u)
    (cluster_nonempty t hA) hAsub (fun _ h => h) hmissing
  have hnd : ¬ Disjoint A B := fun h => hcross (Or.inl h)
  have hnab : ¬ A ⊆ B := fun h => hcross (Or.inr (Or.inl h))
  have hnba : ¬ B ⊆ A := fun h => hcross (Or.inr (Or.inr h))
  have hae : ∃ a, a ∈ A ∧ a ∈ B := by
    by_contra h
    push_neg at h
    exact hnd (Finset.disjoint_left.mpr h)
  have hbe : ∃ b, b ∈ A ∧ b ∉ B := by
    by_contra h
    push_neg at h
    exact hnab h
  have hce : ∃ c, c ∈ B ∧ c ∉ A := by
    by_contra h
    push_neg at h
    exact hnba h
  obtain ⟨a, haA, haB⟩ := hae
  obtain ⟨b, hbA, hbB⟩ := hbe
  obtain ⟨c, hcB, hcA⟩ := hce
  have hrA : r ∉ A := fun h => hroot (hAsub h)
  have hrB : r ∉ B := fun h => hroot (cluster_subset_leaves u hB h)
  have htq : Displays t a b c r :=
    ⟨A, hA, Or.inl ⟨haA, hbA, hcA, hrA⟩⟩
  have huq : Displays u a c b r :=
    ⟨B, hB, Or.inl ⟨haB, hcB, hbB, hrB⟩⟩
  exact displays_exclusive u hu (hdisplay a b c r htq) huq

/-- Quartet determinacy for actual binary hierarchies, with the same external
    outgroup. Equality is of labelled topology, not ordered constructor syntax. -/
theorem clusters_eq_of_displays (t u : Tree α) (ht : Valid t) (hu : Valid u)
    (hsame : leaves t = leaves u) (r : α) (hroot : r ∉ leaves t)
    (hdisplay : ∀ a b c d, Displays t a b c d ↔ Displays u a b c d) :
    clusters t = clusters u := by
  apply Finset.Subset.antisymm
  · exact clusters_subset_of_displays t u hu hsame r
      (by simpa [hsame] using hroot) (fun a b c d => (hdisplay a b c d).mp)
  · exact clusters_subset_of_displays u t ht hsame.symm r hroot
      (fun a b c d => (hdisplay a b c d).mpr)

end AstralHierarchy
