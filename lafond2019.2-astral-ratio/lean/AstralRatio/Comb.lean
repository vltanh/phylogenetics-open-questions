module

public import AstralRatio.Hierarchy

@[expose] public section

namespace AstralHierarchy

variable {α : Type*} [DecidableEq α]

/-- Attach successive singleton branches above a rooted tree. -/
def prepend : List α → Tree α → Tree α
  | [], t => t
  | a :: xs, t => .fork (.leaf a) (prepend xs t)

/-- A caterpillar with ordered prefix and final leaf; always nonempty. -/
def comb (prefix : List α) (last : α) : Tree α := prepend prefix (.leaf last)

theorem leaves_prepend (xs : List α) (t : Tree α) :
    leaves (prepend xs t) = xs.toFinset ∪ leaves t := by
  induction xs with
  | nil => simp [prepend]
  | cons a xs ih =>
    simp [prepend, leaves, ih, Finset.singleton_union, Finset.insert_union]

theorem leaves_comb (xs : List α) (last : α) :
    leaves (comb xs last) = (xs ++ [last]).toFinset := by
  simp [comb, leaves_prepend, leaves, List.toFinset_append]

theorem prepend_append (xs ys : List α) (t : Tree α) :
    prepend (xs ++ ys) t = prepend xs (prepend ys t) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [prepend, ih]

theorem cluster_prepend (xs : List α) (t : Tree α) {A : Finset α}
    (hA : A ∈ clusters t) : A ∈ clusters (prepend xs t) := by
  induction xs with
  | nil => exact hA
  | cons a xs ih => exact right_cluster ih

theorem suffix_cluster (prefix suffix : List α) (last : α) :
    (suffix ++ [last]).toFinset ∈ clusters (comb (prefix ++ suffix) last) := by
  have h := cluster_prepend prefix (comb suffix last)
    (leaves_mem_clusters (comb suffix last))
  simpa [comb, prepend_append, leaves_prepend, leaves, List.toFinset_append] using h

theorem valid_prepend (xs : List α) (t : Tree α) (ht : Valid t)
    (hn : xs.Nodup) (hd : Disjoint xs.toFinset (leaves t)) :
    Valid (prepend xs t) := by
  induction xs with
  | nil => exact ht
  | cons a xs ih =>
    obtain ⟨ha, hxs⟩ := List.nodup_cons.mp hn
    have hdt : Disjoint xs.toFinset (leaves t) := by
      apply Finset.disjoint_left.mpr
      intro x hx hxt
      exact Finset.disjoint_left.mp hd (by simp [hx]) hxt
    have hat : a ∉ leaves t := by
      intro hat
      exact Finset.disjoint_left.mp hd (by simp) hat
    refine ⟨True.intro, ih hxs hdt, ?_⟩
    simp [leaves, leaves_prepend, ha, hat]

theorem valid_comb (xs : List α) (last : α) (hn : (xs ++ [last]).Nodup) :
    Valid (comb xs last) := by
  induction xs with
  | nil => exact True.intro
  | cons a xs ih =>
    obtain ⟨ha, hxs⟩ := List.nodup_cons.mp hn
    change Valid (.fork (.leaf a) (comb xs last))
    refine ⟨True.intro, ih hxs, ?_⟩
    simpa [leaves, leaves_comb] using ha

theorem singleton_cluster (t : Tree α) (a : α) (ha : a ∈ leaves t) :
    {a} ∈ clusters t := by
  induction t with
  | leaf b =>
    have hab : a = b := Finset.mem_singleton.mp ha
    simp [hab, clusters]
  | fork l r ihl ihr =>
    rcases Finset.mem_union.mp ha with hl | hr
    · exact left_cluster (ihl hl)
    · exact right_cluster (ihr hr)

/-- Added caterpillar clusters are singleton branches or contain the entire
    original tree. This identifies every possible new crossing cluster. -/
theorem cluster_prepend_cases (xs : List α) (t : Tree α) {A : Finset α}
    (hA : A ∈ clusters (prepend xs t)) :
    A ∈ clusters t ∨ (∃ a ∈ xs, A = {a}) ∨ leaves t ⊆ A := by
  induction xs with
  | nil => exact Or.inl hA
  | cons a xs ih =>
    simp only [prepend, clusters, Finset.mem_insert, Finset.mem_union,
      Finset.mem_singleton] at hA
    rcases hA with hroot | hleaf | hrest
    · right; right
      rw [hroot]
      intro x hx
      exact Finset.mem_union_right _
        (by rw [leaves_prepend]; exact Finset.mem_union_right _ hx)
    · exact Or.inr (Or.inl ⟨a, by simp, hleaf⟩)
    · rcases ih hrest with h | ⟨b, hb, heq⟩ | h
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨b, List.mem_cons_of_mem _ hb, heq⟩)
      · exact Or.inr (Or.inr h)

end AstralHierarchy
