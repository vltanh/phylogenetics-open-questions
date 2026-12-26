import AdjacencyRigidity.Defs

namespace AdjacencyRigidity
variable {α : Type*} [DecidableEq α]

theorem mate_injective (M : Matching α) : Function.Injective M.mate :=
  M.involutive.injective

@[simp] theorem mate_mate (M : Matching α) (a : α) : M.mate (M.mate a) = a :=
  M.involutive a

theorem mate_ne_mate (M : Matching α) {a b : α} (h : a ≠ b) :
    M.mate a ≠ M.mate b := fun h' => h (mate_injective M h')

theorem force_left (M : Matching α) {a b : α} (h : a ≠ b) :
    (force M a b).mate a = b := by
  simp [force, Equiv.swap_apply_def, h, h.symm, M.noFixed a, (M.noFixed a).symm]

theorem force_right (M : Matching α) {a b : α} (h : a ≠ b) :
    (force M a b).mate b = a := by
  simpa only [force_left M h] using (force M a b).involutive a

theorem force_old_left (M : Matching α) {a b : α} (h : a ≠ b) :
    (force M a b).mate (M.mate a) = M.mate b := by
  simp [force, Equiv.swap_apply_def, mate_ne_mate M h.symm, M.noFixed b]

theorem force_old_right (M : Matching α) {a b : α} (h : a ≠ b) :
    (force M a b).mate (M.mate b) = M.mate a := by
  simpa only [force_old_left M h] using (force M a b).involutive (M.mate a)

theorem force_other (M : Matching α) {a b x : α}
    (ha : x ≠ a) (hb : x ≠ b) (hc : x ≠ M.mate a) (hd : x ≠ M.mate b) :
    (force M a b).mate x = M.mate x := by
  have hma : M.mate x ≠ M.mate a := mate_ne_mate M ha
  have hmb : M.mate x ≠ b := by
    intro h
    apply hd
    simpa only [mate_mate] using congrArg M.mate h
  simp only [force, Equiv.swap_apply_of_ne_of_ne hc hb,
    Equiv.swap_apply_of_ne_of_ne hma hmb]

theorem force_present (M : Matching α) {a b : α} (h : M.mate a = b) :
    force M a b = M := by
  apply Matching.ext
  intro x
  simp [force, h]

theorem force_symm (M : Matching α) {a b : α} (h : a ≠ b) :
    force M a b = force M b a := by
  apply Matching.ext
  intro x
  by_cases hxa : x = a
  · subst x
    rw [force_left M h, force_right M h.symm]
  by_cases hxb : x = b
  · subst x
    rw [force_right M h, force_left M h.symm]
  by_cases hxc : x = M.mate a
  · subst x
    rw [force_old_left M h, force_old_right M h.symm]
  by_cases hxd : x = M.mate b
  · subst x
    rw [force_old_right M h, force_old_left M h.symm]
  rw [force_other M hxa hxb hxc hxd, force_other M hxb hxa hxd hxc]

theorem force_complement (M : Matching α) {a b : α} (h : a ≠ b) :
    force M a b = force M (M.mate a) (M.mate b) := by
  have h' := mate_ne_mate M h
  apply Matching.ext
  intro x
  by_cases hxa : x = a
  · subst x
    rw [force_left M h]
    simpa only [mate_mate] using (force_old_left M h').symm
  by_cases hxb : x = b
  · subst x
    rw [force_right M h]
    simpa only [mate_mate] using (force_old_right M h').symm
  by_cases hxc : x = M.mate a
  · subst x
    rw [force_old_left M h, force_left M h']
  by_cases hxd : x = M.mate b
  · subst x
    rw [force_old_right M h, force_right M h']
  rw [force_other M hxa hxb hxc hxd]
  symm
  exact force_other M hxc hxd (by simpa only [mate_mate] using hxa)
    (by simpa only [mate_mate] using hxb)

/-- A missing adjacency has exactly one DCJ successor in which it is present. -/
theorem creation_unique {M N : Matching α} {a b : α}
    (old : M.mate a ≠ b) (step : DCJ M N) (new : N.mate a = b) :
    N = force M a b := by
  rcases step with ⟨u, v, huv, _, rfl⟩
  by_cases ha : a = u
  · subst a
    have hb : b = v := new.symm.trans (force_left M huv)
    subst b
    rfl
  by_cases hb : a = v
  · subst a
    have hb : b = u := new.symm.trans (force_right M huv)
    subst b
    exact force_symm M huv
  by_cases hc : a = M.mate u
  · subst a
    have hb : b = M.mate v := new.symm.trans (force_old_left M huv)
    subst b
    exact force_complement M huv
  by_cases hd : a = M.mate v
  · subst a
    have hb : b = M.mate u := new.symm.trans (force_old_right M huv)
    subst b
    exact (force_complement M huv).trans (force_symm M (mate_ne_mate M huv))
  exact (old ((force_other M ha hb hc hd).symm.trans new)).elim

theorem force_preserves (M : Matching α) {a b c d : α}
    (edge : M.mate c = d) (hca : c ≠ a) (hcb : c ≠ b)
    (hda : d ≠ a) (hdb : d ≠ b) : (force M a b).mate c = d := by
  have hc : c ≠ M.mate a := by
    intro h
    have := congrArg M.mate h
    simp only [edge, mate_mate] at this
    exact hda this
  have hd : c ≠ M.mate b := by
    intro h
    have := congrArg M.mate h
    simp only [edge, mate_mate] at this
    exact hdb this
  rw [force_other M hca hcb hc hd, edge]

/-- Complete two prescribed disjoint adjacencies by two explicit forcing operations. -/
theorem complete_two (M : Matching α) {a b c d : α}
    (hab : a ≠ b) (hcd : c ≠ d) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) :
    ∃ S : Matching α, S.mate a = b ∧ S.mate c = d := by
  refine ⟨force (force M a b) c d, ?_, force_left _ hcd⟩
  exact force_preserves _ (force_left M hab) hac had hbc hbd

/-- Any two disjoint adjacencies can be the two newly created edges of one DCJ. -/
theorem common_creation (M : Matching α) {a b c d : α}
    (hab : a ≠ b) (hcd : c ≠ d) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) :
    ∃ S : Matching α, S.mate a ≠ b ∧ S.mate c ≠ d ∧
      force S a b = force S c d := by
  obtain ⟨S, hSa, hSb⟩ := complete_two M hac hbd hab had hbc.symm hcd
  have hSc : S.mate c = a := by simpa only [hSa] using S.involutive a
  refine ⟨S, ?_, ?_, ?_⟩
  · simpa only [hSa] using hbc.symm
  · simpa only [hSc] using had
  simpa only [hSa, hSb] using force_complement S hab

end AdjacencyRigidity
