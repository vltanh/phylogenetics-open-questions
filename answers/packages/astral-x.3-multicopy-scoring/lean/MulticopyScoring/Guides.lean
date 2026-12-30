module

public import MulticopyScoring.Prune

@[expose] public section

noncomputable section
open Finset MulticopyScoringDraft

namespace MulticopyScoring

variable {S : Type*} [DecidableEq S]

theorem names_nonempty (t : Family S) : (names t).Nonempty := by
  induction t with
  | leaf s => exact singleton_nonempty _
  | node flag l r hl _ => exact hl.mono subset_union_left

/-- `thm:guides` Pruning a speciation subtree preserves its immediate split. -/
theorem guide_transition (l r : Family S) (h : Disjoint (names l) (names r))
    (missing : List S) :
    displays (names l) (names r) (guide (.node true l r) missing) := by
  let a := prune l ∅
  let b := prune r (∅ ∪ names l)
  have ha : members a = names l := by simp [a, pruned_names]
  have hb : members b = names r := by
    simp [b, pruned_names, sdiff_eq_self_of_disjoint h.symm]
  have hl : (members a).Nonempty := ha.symm ▸ names_nonempty l
  have hr : (members b).Nonempty := hb.symm ▸ names_nonempty r
  change displays _ _ (splice (splice a b) (extra missing))
  rw [splice_nonempty hl hr]
  have hd : displays (names l) (names r) (.join a b) := Or.inl ⟨ha,hb⟩
  cases extra missing with
  | empty => exact hd
  | tip _ => exact Or.inr (Or.inl hd)
  | join _ _ => exact Or.inr (Or.inl hd)

/-- `thm:guides` Every witnessed split occurs in a complete candidate guide. -/
theorem generated_transition (A B X : Finset S) (t : Family S)
    (ht : valid t) (hx : names t ⊆ X) (hw : witnessed A B t) :
    ∃ g ∈ candidates X t, members g = X ∧ proper g ∧ displays A B g := by
  induction t with
  | leaf s => exact False.elim hw
  | node flag l r hl hr =>
      obtain ⟨hv, hu, h⟩ := ht
      rw [names, union_subset_iff] at hx
      rw [candidates]
      rcases hw with ⟨rfl,rfl,rfl⟩ | hleft | hright
      · let z := X \ (names l ∪ names r)
        have he := complete_guide X (.node true l r) (union_subset_iff.mpr hx)
          z.toList z.nodup_toList z.toList_toFinset
        exact ⟨guide (.node true l r) z.toList, by simp [z],
          he.1, he.2, guide_transition _ _ (h rfl) _⟩
      · obtain ⟨g,hg,he⟩ := hl hv hx.1 hleft
        exact ⟨g,List.mem_append_right _ (List.mem_append_left _ hg),he⟩
      · obtain ⟨g,hg,he⟩ := hr hu hx.2 hright
        exact ⟨g,List.mem_append_right _ (List.mem_append_right _ hg),he⟩

/-- `thm:guides` Bound guide generation by the number of internal family nodes. -/
theorem candidate_count (X : Finset S) (t : Family S) :
    (candidates X t).length + 1 ≤ tips t := by
  induction t with
  | leaf s => simp [tips, candidates]
  | node flag l r hl hr =>
      cases flag <;> simp [tips, candidates] <;> omega

end MulticopyScoring
