module

public import MulticopyScoring.GuideDefs

@[expose] public section

noncomputable section
open Finset MulticopyScoringDraft

namespace MulticopyScoring

variable {S : Type*} [DecidableEq S]

theorem splice_names (l r : Guide S) : members (splice l r) = members l ∪ members r := by
  cases l <;> cases r <;> simp [splice, members]

theorem splice_nonempty {l r : Guide S}
    (hl : (members l).Nonempty) (hr : (members r).Nonempty) : splice l r = .join l r := by
  cases l <;> cases r <;> first | rfl | simp [members] at hl hr

theorem proper_nonempty {g : Guide S} (hg : proper g) (he : ¬ (members g).Nonempty) :
    g = .empty := by
  cases g with
  | empty => rfl
  | tip s => simp [members] at he
  | join l r =>
      exact (he (hg.2.2.1.mono subset_union_left)).elim

theorem splice_proper {l r : Guide S} (hl : proper l) (hr : proper r)
    (h : Disjoint (members l) (members r)) : proper (splice l r) := by
  by_cases a : (members l).Nonempty
  · by_cases b : (members r).Nonempty
    · rw [splice_nonempty a b]
      exact ⟨hl,hr,a,b,h⟩
    · rw [proper_nonempty hr b]
      cases l <;> exact hl
  · rw [proper_nonempty hl a]
    exact hr

/-- `lem:prune` Pruning retains exactly the species outside the exclusion set. -/
theorem pruned_names (t : Family S) (seen : Finset S) :
    members (prune t seen) = names t \ seen := by
  induction t generalizing seen with
  | leaf a =>
      ext x
      by_cases hx : x = a
      · subst x
        by_cases h : a ∈ seen <;> simp [prune, names, h, members]
      · by_cases h : a ∈ seen <;> simp [prune, names, h, members, hx]
  | node flag l r hl hr =>
      rw [prune, splice_names, hl, hr, names]
      ext x
      simp only [mem_union, mem_sdiff]
      tauto

/-- `lem:prune` The pruned tree is single-copy and has no empty child. -/
theorem pruned_proper (t : Family S) (seen : Finset S) : proper (prune t seen) := by
  induction t generalizing seen with
  | leaf s => simp only [prune]; split <;> exact trivial
  | node flag l r hl hr =>
      rw [prune]
      apply splice_proper (hl _) (hr _)
      rw [pruned_names, pruned_names, disjoint_left]
      intro x hx hy
      exact (mem_sdiff.mp hy).2 (mem_union_right _ (mem_sdiff.mp hx).1)

theorem extra_names (xs : List S) : members (extra xs) = xs.toFinset := by
  induction xs with
  | nil => simp [members, extra]
  | cons a xs ih => simp [extra, splice_names, members, ih]

theorem extra_proper (xs : List S) (h : xs.Nodup) : proper (extra xs) := by
  induction xs with
  | nil => trivial
  | cons a xs ih =>
      have hh := List.nodup_cons.mp h
      rw [extra]
      apply splice_proper (by trivial) (ih hh.2)
      simp [members, extra_names, hh.1]

/-- `lem:prune` Extending by the missing species gives a complete single-copy guide. -/
theorem complete_guide (X : Finset S) (t : Family S) (ht : names t ⊆ X)
    (missing : List S) (hd : missing.Nodup) (h : missing.toFinset = X \ names t) :
    members (guide t missing) = X ∧ proper (guide t missing) := by
  constructor
  · rw [guide, splice_names, pruned_names, sdiff_empty, extra_names, h, union_sdiff_of_subset ht]
  · apply splice_proper (pruned_proper _ _) (extra_proper _ hd)
    rw [pruned_names, sdiff_empty, extra_names, h]
    exact disjoint_sdiff

end MulticopyScoring
