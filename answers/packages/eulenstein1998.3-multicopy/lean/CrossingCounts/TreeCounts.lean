import CrossingCounts.Defs

namespace CrossingCounts.Tree

variable {α : Type*}

@[simp] lemma hits_leaf (p : α → Bool) (a : α) :
    (leaf a).hits p = tally (p a) := by
  cases h : p a <;> simp [hits, labels, tally, h]

@[simp] lemma hits_fork (p : α → Bool) (l r : Tree α) :
    (fork l r).hits p = l.hits p + r.hits p := by
  simp [hits, labels]

lemma all_implies_some (p : α → Bool) (t : Tree α) :
    t.allMarked p = true → t.someMarked p = true := by
  induction t with
  | leaf a => exact fun h => h
  | fork l r ihl ihr =>
    simp only [allMarked, someMarked, Bool.and_eq_true, Bool.or_eq_true]
    exact fun h => Or.inl (ihl h.1)

lemma covered_frontier (p : α → Bool) (t : Tree α) (h : t.allMarked p = true) :
    t.frontier p = 1 := by
  cases t with
  | leaf a => simp [frontier, tally, allMarked] at h ⊢; simp [h]
  | fork l r =>
    have hh : l.allMarked p && r.allMarked p := by simpa [allMarked] using h
    simp [frontier, hh]

theorem retained_count (p : α → Bool) (t : Tree α) :
    t.retainedForks p + tally (t.someMarked p) = t.hits p := by
  induction t with
  | leaf a => simp [retainedForks, countForks, someMarked]
  | fork l r ihl ihr =>
    rw [hits_fork]
    change l.retainedForks p + r.retainedForks p +
      tally (l.someMarked p && r.someMarked p) + tally (l.someMarked p || r.someMarked p) =
      l.hits p + r.hits p
    cases hl : l.someMarked p <;> cases hr : r.someMarked p <;>
      simp [hl, hr, tally] at ihl ihr ⊢ <;> omega

theorem full_count (p : α → Bool) (t : Tree α) :
    t.fullForks p + t.frontier p = t.hits p := by
  induction t with
  | leaf a => simp [fullForks, countForks, frontier]
  | fork l r ihl ihr =>
    rw [hits_fork]
    change l.fullForks p + r.fullForks p + tally (l.allMarked p && r.allMarked p) +
      (if l.allMarked p && r.allMarked p then 1 else l.frontier p + r.frontier p) =
      l.hits p + r.hits p
    by_cases h : l.allMarked p && r.allMarked p = true
    · have both : l.allMarked p = true ∧ r.allMarked p = true := by simpa using h
      obtain ⟨hl, hr⟩ := both
      have hfl := covered_frontier p l hl
      have hfr := covered_frontier p r hr
      simp [hl, hr, tally]
      omega
    · have hf : (l.allMarked p && r.allMarked p) = false := Bool.eq_false_of_not_eq_true h
      simp [hf, tally]
      omega

lemma external_partition (p : α → Bool) (t : Tree α) :
    t.externalForks p + t.fullForks p = t.retainedForks p := by
  induction t with
  | leaf a => rfl
  | fork l r ihl ihr =>
    change l.externalForks p + r.externalForks p +
        tally (l.someMarked p && r.someMarked p && !(l.allMarked p && r.allMarked p)) +
        (l.fullForks p + r.fullForks p + tally (l.allMarked p && r.allMarked p)) =
      l.retainedForks p + r.retainedForks p + tally (l.someMarked p && r.someMarked p)
    by_cases h : l.allMarked p && r.allMarked p = true
    · have both : l.allMarked p = true ∧ r.allMarked p = true := by simpa using h
      obtain ⟨hl, hr⟩ := both
      have hml := all_implies_some p l hl
      have hmr := all_implies_some p r hr
      simp [hl, hr, hml, hmr, tally]
      omega
    · have hf : (l.allMarked p && r.allMarked p) = false := Bool.eq_false_of_not_eq_true h
      simp [hf, tally]
      omega

/-- The retained forks above the clade number one fewer than its occupied
frontier, and both counts vanish for an empty clade. -/
theorem external_count (p : α → Bool) (t : Tree α) :
    t.externalForks p + tally (t.someMarked p) = t.frontier p := by
  have h₁ := retained_count p t
  have h₂ := full_count p t
  have h₃ := external_partition p t
  omega

theorem entering_frontier (p : α → Bool) (t : Tree α) :
    t.enteringEdges p + tally (t.allMarked p) = t.frontier p := by
  induction t with
  | leaf a => simp [enteringEdges, allMarked, frontier]
  | fork l r ihl ihr =>
    have frontL := covered_frontier p l
    have frontR := covered_frontier p r
    cases hl : l.allMarked p <;> cases hr : r.allMarked p <;>
      simp [enteringEdges, allMarked, frontier, hl, hr, tally] at ihl ihr frontL frontR ⊢ <;>
      omega

end CrossingCounts.Tree
