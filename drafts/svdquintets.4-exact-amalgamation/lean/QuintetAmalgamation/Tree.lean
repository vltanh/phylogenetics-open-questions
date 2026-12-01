module

public import QuintetAmalgamation.Defs

@[expose] public section

/-!
Actual finite binary trees and deletion/suppression pruning.  `empty` is a
pruning result, never an admissible inference tree.  Ordered children are used
only as representatives: the later scoring functions are symmetric.
-/
namespace QuintetAmalgamation

variable {α β : Type*}

namespace Tree

def size : Tree α → ℕ
  | empty => 0
  | leaf _ => 1
  | fork l r => size l + size r

@[simp] theorem length_labels (t : Tree α) : t.labels.length = t.size := by
  induction t <;> simp_all [labels, size]

@[simp] theorem labels_join (l r : Tree α) :
    (join l r).labels = l.labels ++ r.labels := by
  cases l <;> cases r <;> simp [join, labels]

theorem reduced_join {l r : Tree α} (hl : l.Reduced) (hr : r.Reduced) :
    (join l r).Reduced := by
  cases l <;> cases r <;> simp_all [join, Reduced]

@[simp] theorem labels_prune (pick : α → Option β) (t : Tree α) :
    (prune pick t).labels = t.labels.filterMap pick := by
  induction t with
  | empty => rfl
  | leaf a => cases h : pick a <;> simp [prune, h, labels]
  | fork l r ihl ihr => simp [prune, labels, ihl, ihr]

theorem reduced_prune (pick : α → Option β) (t : Tree α) :
    (prune pick t).Reduced := by
  induction t with
  | empty => trivial
  | leaf a => cases h : pick a <;> simp [prune, h, Reduced]
  | fork l r ihl ihr => exact reduced_join ihl ihr

theorem good_prune (pick : α → Option β) (t : Tree α)
    (h : (t.labels.filterMap pick).Nodup) : (prune pick t).Good :=
  ⟨reduced_prune pick t, by simpa using h⟩

theorem size_pos {t : Tree α} (hr : t.Reduced) (hn : t ≠ empty) : 0 < t.size := by
  induction t with
  | empty => exact False.elim (hn rfl)
  | leaf a => simp [size]
  | fork l r ihl ihr =>
      have hp := ihl hr.1 hr.2.2.1
      simp only [size]
      omega

variable [DecidableEq α]

theorem leaves_eq_toFinset (t : Tree α) : t.leaves = t.labels.toFinset := by
  induction t <;> simp_all [leaves, labels]

@[simp] theorem leaves_join (l r : Tree α) :
    (join l r).leaves = l.leaves ∪ r.leaves := by
  cases l <;> cases r <;> simp [join, leaves]

theorem good_card {t : Tree α} (h : t.Good) : t.leaves.card = t.size := by
  rw [leaves_eq_toFinset, List.toFinset_card_of_nodup h.2, length_labels]

theorem leaves_nonempty {t : Tree α} (h : t.Good) (hn : t ≠ empty) :
    t.leaves.Nonempty := by
  apply Finset.card_pos.mp
  rw [good_card h]
  exact size_pos h.1 hn

@[simp] theorem good_leaf (a : α) : (leaf a).Good := by
  simp [Good, Reduced, labels]

theorem good_fork_iff (l r : Tree α) :
    (fork l r).Good ↔
      l.Good ∧ r.Good ∧ l ≠ empty ∧ r ≠ empty ∧ Disjoint l.leaves r.leaves := by
  constructor
  · rintro ⟨⟨hl, hr, hnl, hnr⟩, hn⟩
    rcases List.nodup_append.mp hn with ⟨hnl', hnr', hd⟩
    refine ⟨⟨hl, hnl'⟩, ⟨hr, hnr'⟩, hnl, hnr, ?_⟩
    apply Finset.disjoint_left.mpr
    intro a ha hb
    exact hd a (by simpa only [leaves_eq_toFinset, List.mem_toFinset] using ha)
      a (by simpa only [leaves_eq_toFinset, List.mem_toFinset] using hb) rfl
  · rintro ⟨⟨hl, hnl'⟩, ⟨hr, hnr'⟩, hnl, hnr, hd⟩
    refine ⟨⟨hl, hr, hnl, hnr⟩, List.nodup_append.mpr ⟨hnl', hnr', ?_⟩⟩
    intro a ha b hb hab
    subst b
    exact Finset.disjoint_left.mp hd
      (by simpa only [leaves_eq_toFinset, List.mem_toFinset] using ha)
      (by simpa only [leaves_eq_toFinset, List.mem_toFinset] using hb)

theorem leaves_fork_sdiff_left {l r : Tree α} (h : (fork l r).Good) :
    (fork l r).leaves \ l.leaves = r.leaves := by
  have hd := ((good_fork_iff l r).mp h).2.2.2.2
  ext a
  simp only [leaves, Finset.mem_sdiff, Finset.mem_union]
  constructor
  · rintro ⟨ha, hn⟩
    exact ha.resolve_left hn
  · intro ha
    exact ⟨Or.inr ha, fun hb => Finset.disjoint_left.mp hd hb ha⟩

end Tree

variable [DecidableEq α]

/-- All nonempty proper left parts. The right part is `A \ B`. -/

@[simp] theorem mem_splits {A B : Finset α} :
    B ∈ splits A ↔ B ⊆ A ∧ B.Nonempty ∧ B ≠ A := by
  simp [splits]

theorem split_right_nonempty {A B : Finset α} (h : B ∈ splits A) :
    (A \ B).Nonempty := by
  rcases mem_splits.mp h with ⟨hs, hn, hne⟩
  apply Finset.sdiff_nonempty_of_card_lt_card
  exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hs, hne⟩)

theorem split_cards_lt {A B : Finset α} (h : B ∈ splits A) :
    B.card < A.card ∧ (A \ B).card < A.card := by
  rcases mem_splits.mp h with ⟨hs, hn, hne⟩
  have hl := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hs, hne⟩)
  have hp := Finset.card_pos.mpr hn
  have he := Finset.card_sdiff_add_card_eq_card hs
  omega

theorem fork_left_mem_splits {l r : Tree α} (h : (Tree.fork l r).Good) :
    l.leaves ∈ splits (Tree.fork l r).leaves := by
  rcases (Tree.good_fork_iff l r).mp h with ⟨hl, hr, hnl, hnr, hd⟩
  refine mem_splits.mpr ⟨Finset.subset_union_left, Tree.leaves_nonempty hl hnl, ?_⟩
  intro he
  rcases Tree.leaves_nonempty hr hnr with ⟨a, ha⟩
  have hb : a ∈ l.leaves := by rw [he]; exact Finset.mem_union_right _ ha
  exact Finset.disjoint_left.mp hd hb ha

/-- Ordered representatives for the certificate. A multiset avoids testing
tree equality to deduplicate intermediate products. -/
def allTrees : ℕ → Finset α → Multiset (Tree α)
  | 0, _ => 0
  | fuel + 1, A =>
      if A.card = 1 then A.val.map Tree.leaf
      else (splits A).val.bind fun B =>
        (allTrees fuel B).bind fun l =>
          (allTrees fuel (A \ B)).map (Tree.fork l)

/-- The enumeration covers actual reduced, distinct-label trees, not assumed shapes. -/
theorem allTrees_complete (fuel : ℕ) (t : Tree α) (hg : t.Good)
    (hn : t ≠ Tree.empty) (hs : t.size ≤ fuel) : t ∈ allTrees fuel t.leaves := by
  induction fuel generalizing t with
  | zero =>
      have hp := Tree.size_pos hg.1 hn
      omega
  | succ fuel ih =>
      cases t with
      | empty => exact False.elim (hn rfl)
      | leaf a => simp [allTrees, Tree.leaves]
      | fork l r =>
          rcases (Tree.good_fork_iff l r).mp hg with ⟨hl, hr, hnl, hnr, hd⟩
          have hpl := Tree.size_pos hl.1 hnl
          have hpr := Tree.size_pos hr.1 hnr
          have hsl : l.size ≤ fuel := by simp only [Tree.size] at hs; omega
          have hsr : r.size ≤ fuel := by simp only [Tree.size] at hs; omega
          have hc : (Tree.fork l r).leaves.card ≠ 1 := by
            rw [Tree.good_card hg]
            simp only [Tree.size]
            omega
          rw [allTrees, if_neg hc]
          refine Multiset.mem_bind.mpr ⟨l.leaves, fork_left_mem_splits hg, ?_⟩
          refine Multiset.mem_bind.mpr ⟨l, ih l hl hnl hsl, ?_⟩
          refine Multiset.mem_map.mpr ⟨r, ?_, rfl⟩
          rw [Tree.leaves_fork_sdiff_left hg]
          exact ih r hr hnr hsr

end QuintetAmalgamation
