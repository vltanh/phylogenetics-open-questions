module

public import AllRootMisfits.Defs

@[expose] public section
namespace AllRootMisfits
variable {α : Type*} [DecidableEq α]

theorem mergeSet_nonempty (s t : Finset α) (hs : s.Nonempty) (ht : t.Nonempty) :
    (mergeSet s t).Nonempty := by
  unfold mergeSet
  split_ifs with h
  · exact h
  · exact hs.mono Finset.subset_union_left

theorem mergeSet_subset (s t : Finset α) : mergeSet s t ⊆ s ∪ t := by
  intro a ha
  unfold mergeSet at ha
  split_ifs at ha with h
  · exact Finset.mem_union_left _ (Finset.mem_inter.mp ha).1
  · exact ha

theorem merge_local_lower (s t : Finset α) (parent a : α) :
    mergeExtra s t + miss (mergeSet s t) parent ≤
      miss s a + miss t a + mismatch parent a := by
  by_cases hi : (s ∩ t).Nonempty
  · by_cases hp : parent ∈ s ∩ t
    · simp [mergeExtra, mergeSet, hi, miss, hp]
    · have hbad : parent ∉ s ∨ parent ∉ t := by
        simpa only [Finset.mem_inter, not_and_or] using hp
      by_cases he : parent = a
      · subst a
        rcases hbad with hs | ht
        · simp [mergeExtra, mergeSet, hi, miss, hp, hs, mismatch]
        · simp [mergeExtra, mergeSet, hi, miss, hp, ht, mismatch]
      · simp [mergeExtra, mergeSet, hi, miss, hp, mismatch, he]
  · have disj : ∀ a, a ∈ s → a ∉ t := by
      intro a hs ht
      exact hi ⟨a, Finset.mem_inter.mpr ⟨hs, ht⟩⟩
    by_cases hp : parent ∈ s ∪ t
    · by_cases hs : a ∈ s
      · have ht := disj a hs
        simp [mergeExtra, mergeSet, hi, miss, hp, hs, ht]
      · simp [mergeExtra, mergeSet, hi, miss, hp, hs] <;> omega
    · have hps : parent ∉ s := fun h => hp (Finset.mem_union_left _ h)
      have hpt : parent ∉ t := fun h => hp (Finset.mem_union_right _ h)
      by_cases he : parent = a
      · subst a
        simp [mergeExtra, mergeSet, hi, miss, hp, hps, hpt, mismatch]
      · by_cases hs : a ∈ s
        · have ht := disj a hs
          simp [mergeExtra, mergeSet, hi, miss, hp, hs, ht, mismatch, he]
        · simp [mergeExtra, mergeSet, hi, miss, hp, hs, mismatch, he]

theorem merge_local_attained (s t : Finset α) (hs : s.Nonempty) (ht : t.Nonempty)
    (parent : α) :
    ∃ a, mergeExtra s t + miss (mergeSet s t) parent =
      miss s a + miss t a + mismatch parent a := by
  by_cases hi : (s ∩ t).Nonempty
  · by_cases hp : parent ∈ s ∩ t
    · refine ⟨parent, ?_⟩
      rcases Finset.mem_inter.mp hp with ⟨hps, hpt⟩
      simp [mergeExtra, mergeSet, hi, miss, hp, hps, hpt, mismatch]
    · obtain ⟨a, ha⟩ := hi
      have he : parent ≠ a := by rintro rfl; exact hp ha
      have hne : (s ∩ t).Nonempty := ⟨a, ha⟩
      rcases Finset.mem_inter.mp ha with ⟨has, hat⟩
      exact ⟨a, by simp [mergeExtra, mergeSet, hne, miss, hp, has, hat, mismatch, he]⟩
  · have disj : ∀ a, a ∈ s → a ∉ t := by
      intro a has hat
      exact hi ⟨a, Finset.mem_inter.mpr ⟨has, hat⟩⟩
    by_cases hp : parent ∈ s ∪ t
    · refine ⟨parent, ?_⟩
      rcases Finset.mem_union.mp hp with hps | hpt
      · have hpt := disj parent hps
        simp [mergeExtra, mergeSet, hi, miss, hp, hps, hpt, mismatch]
      · have hps : parent ∉ s := fun h => disj parent h hpt
        simp [mergeExtra, mergeSet, hi, miss, hp, hps, hpt, mismatch]
    · obtain ⟨a, has⟩ := hs
      have hat := disj a has
      have he : parent ≠ a := by
        rintro rfl
        exact hp (Finset.mem_union_left _ has)
      exact ⟨a, by simp [mergeExtra, mergeSet, hi, miss, hp, has, hat, mismatch, he]⟩

theorem fitch_nonempty (t : Tree α) : (fitch t).states.Nonempty := by
  induction t with
  | leaf a => exact Finset.singleton_nonempty a
  | fork l r hl hr => exact mergeSet_nonempty _ _ hl hr

theorem fitch_states_subset (t : Tree α) : (fitch t).states ⊆ leafStates t := by
  induction t with
  | leaf a => exact Finset.Subset.refl _
  | fork l r hl hr =>
      exact (mergeSet_subset _ _).trans (Finset.union_subset_union hl hr)

/-- The summary's response is a lower bound on every literal ancestral extension. -/
theorem boundary_lower (t : Tree α) (x : Extension t) (parent : α) :
    response (fitch t) parent ≤ boundaryCost t x parent := by
  induction t generalizing parent with
  | leaf a => simp [fitch, single, response, miss, boundaryCost, mismatch, eq_comm]
  | fork l r hl hr =>
      rcases x with ⟨a, xl, xr⟩
      have h1 := hl xl a
      have h2 := hr xr a
      have h3 := merge_local_lower (fitch l).states (fitch r).states parent a
      simp only [response] at h1 h2
      change (fitch l).score + (fitch r).score +
        mergeExtra (fitch l).states (fitch r).states +
        miss (mergeSet (fitch l).states (fitch r).states) parent ≤
          boundaryCost l xl a + boundaryCost r xr a + mismatch parent a
      omega

/-- A genuine extension attains the response; no optimality recurrence is assumed. -/
theorem boundary_attained (t : Tree α) (parent : α) :
    ∃ x : Extension t, boundaryCost t x parent = response (fitch t) parent := by
  induction t generalizing parent with
  | leaf a =>
      refine ⟨PUnit.unit, ?_⟩
      simp [fitch, single, response, miss, boundaryCost, mismatch, eq_comm]
  | fork l r hl hr =>
      obtain ⟨a, ha⟩ := merge_local_attained (fitch l).states (fitch r).states
        (fitch_nonempty l) (fitch_nonempty r) parent
      obtain ⟨xl, hxl⟩ := hl a
      obtain ⟨xr, hxr⟩ := hr a
      refine ⟨⟨a, xl, xr⟩, ?_⟩
      simp only [boundaryCost, hxl, hxr, fitch, response, join]
      omega

theorem stem_optimal (zero : α) (t : Tree α) :
    (∀ x : Extension t, stemCost zero t ≤ boundaryCost t x zero) ∧
    ∃ x : Extension t, boundaryCost t x zero = stemCost zero t :=
  ⟨fun x => boundary_lower t x zero, boundary_attained t zero⟩

theorem boundary_internal (t : Tree α) (x : Extension t) (parent : α) :
    boundaryCost t x parent = internalCost t x + mismatch parent (rootState t x) := by
  cases t <;> simp [boundaryCost, internalCost, rootState]

theorem internal_lower (t : Tree α) (x : Extension t) :
    (fitch t).score ≤ internalCost t x := by
  have h := boundary_lower t x (rootState t x)
  rw [boundary_internal] at h
  simp [mismatch, response] at h
  omega

theorem unrooted_optimal (t : Tree α) :
    (∀ x : Extension t, (fitch t).score ≤ internalCost t x) ∧
    ∃ x : Extension t, internalCost t x = (fitch t).score := by
  refine ⟨internal_lower t, ?_⟩
  obtain ⟨a, ha⟩ := fitch_nonempty t
  obtain ⟨x, hx⟩ := boundary_attained t a
  rw [boundary_internal] at hx
  simp only [response, miss, if_pos ha, Nat.add_zero] at hx
  have hl := internal_lower t x
  exact ⟨x, by omega⟩

theorem join_comm (s t : Summary α) : join s t = join t s := by
  cases s; cases t
  simp [join, mergeSet, mergeExtra, Finset.inter_comm, Finset.union_comm, Nat.add_comm]

theorem inter_union_nonempty (s t u : Finset α) :
    ((s ∪ t) ∩ u).Nonempty ↔ (s ∩ u).Nonempty ∨ (t ∩ u).Nonempty := by
  constructor
  · rintro ⟨a, ha⟩
    rcases Finset.mem_inter.mp ha with ⟨hst, hu⟩
    rcases Finset.mem_union.mp hst with hs | ht
    · exact Or.inl ⟨a, Finset.mem_inter.mpr ⟨hs, hu⟩⟩
    · exact Or.inr ⟨a, Finset.mem_inter.mpr ⟨ht, hu⟩⟩
  · rintro (⟨a, ha⟩ | ⟨a, ha⟩)
    · exact ⟨a, Finset.mem_inter.mpr
        ⟨Finset.mem_union_left _ (Finset.mem_inter.mp ha).1, (Finset.mem_inter.mp ha).2⟩⟩
    · exact ⟨a, Finset.mem_inter.mpr
        ⟨Finset.mem_union_right _ (Finset.mem_inter.mp ha).1, (Finset.mem_inter.mp ha).2⟩⟩

theorem mergeExtra_triple (s t u : Finset α) :
    mergeExtra s t + mergeExtra (mergeSet s t) u =
      if (s ∩ t ∩ u).Nonempty then 0 else
      if (s ∩ t).Nonempty ∨ (s ∩ u).Nonempty ∨ (t ∩ u).Nonempty then 1 else 2 := by
  by_cases hst : (s ∩ t).Nonempty
  · simp [mergeExtra, mergeSet, hst]
  · have hstu : ¬ (s ∩ t ∩ u).Nonempty := by
      rintro ⟨a, ha⟩
      exact hst ⟨a, (Finset.mem_inter.mp ha).1⟩
    have hstu' : ¬ (s ∩ (t ∩ u)).Nonempty := by
      simpa only [Finset.inter_assoc] using hstu
    by_cases hsu : (s ∩ u).Nonempty <;> by_cases htu : (t ∩ u).Nonempty <;>
      simp [mergeExtra, mergeSet, hst, hstu, hstu', inter_union_nonempty, hsu, htu]

/-- Only the score is associative. The Fitch state set generally is not. -/
theorem join_score_assoc (s t u : Summary α) :
    (join (join s t) u).score = (join s (join t u)).score := by
  have h1 := mergeExtra_triple s.states t.states u.states
  have h2 := mergeExtra_triple t.states u.states s.states
  have htri : t.states ∩ u.states ∩ s.states = s.states ∩ t.states ∩ u.states := by
    ext a; simp only [Finset.mem_inter]; tauto
  have hor :
      ((t.states ∩ u.states).Nonempty ∨ (t.states ∩ s.states).Nonempty ∨
        (u.states ∩ s.states).Nonempty) ↔
      ((s.states ∩ t.states).Nonempty ∨ (s.states ∩ u.states).Nonempty ∨
        (t.states ∩ u.states).Nonempty) := by
    rw [Finset.inter_comm t.states s.states, Finset.inter_comm u.states s.states]
    exact ⟨fun h => h.elim (fun htu => Or.inr (Or.inr htu))
      (fun h => h.elim Or.inl (fun hsu => Or.inr (Or.inl hsu))),
      fun h => h.elim (fun hst => Or.inr (Or.inl hst))
        (fun h => h.elim (fun hsu => Or.inr (Or.inr hsu)) Or.inl)⟩
  simp only [htri, hor] at h2
  have hc : mergeExtra (mergeSet t.states u.states) s.states =
      mergeExtra s.states (mergeSet t.states u.states) := by
    unfold mergeExtra
    rw [Finset.inter_comm (mergeSet t.states u.states) s.states]
  rw [hc] at h2
  simp only [join]
  omega

end AllRootMisfits
