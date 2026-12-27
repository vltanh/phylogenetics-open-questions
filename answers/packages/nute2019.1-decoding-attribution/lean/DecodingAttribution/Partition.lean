module
public import DecodingAttribution.Defs

@[expose] public noncomputable section
namespace DecodingAttribution

private lemma width_trace {m : ℕ} (A : Alignment m) :
    (A.map Finset.card).sum = ∑ i : Fin m, (rowTrace i A).length := by
  induction A with
  | nil => simp [rowTrace]
  | cons C T ih =>
    have h : (∑ i : Fin m, (C.filter fun p => p.1 = i).card) = C.card := by
      simpa using Finset.sum_card_fiberwise_eq_card_filter C Finset.univ Prod.fst
    have len (i : Fin m) : (rowTrace i (C :: T)).length =
        (C.filter fun p => p.1 = i).card + (rowTrace i T).length := by simp [rowTrace]
    simp only [List.map_cons, List.sum_cons, len, Finset.sum_add_distrib, h, ih]

theorem total_width {m : ℕ} (lengths : Counts m) (A : Alignment m) (hA : Valid lengths A) :
    (A.map Finset.card).sum = ∑ i, lengths i := by
  simp only [width_trace, hA.2, List.length_range]

private lemma step_bound {m : ℕ} (A : Alignment m) (c : Counts m) (s : Transition m)
    (hs : s ∈ transitions c A) : c ≤ s.1 ∧ s.2.2 ∈ A := by
  induction A generalizing c with
  | nil => simp [transitions] at hs
  | cons C T ih =>
    rw [transitions, List.mem_cons] at hs
    rcases hs with rfl | h
    · exact ⟨le_rfl, List.mem_cons_self⟩
    · obtain ⟨hl, hm⟩ := ih (addColumn c C) h
      exact ⟨le_trans (fun i => Nat.le_add_right _ _) hl, List.mem_cons_of_mem _ hm⟩

private lemma step_of_column {m : ℕ} (C : Column m) (A : Alignment m) (c : Counts m)
    (h : C ∈ A) : ∃ s ∈ transitions c A, s.2.2 = C := by
  induction A generalizing c with
  | nil => simp at h
  | cons H T ih =>
    rw [transitions]
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨_, List.mem_cons_self, rfl⟩
    · obtain ⟨s, hs, eq⟩ := ih (addColumn c H) h
      exact ⟨s, List.mem_cons_of_mem _ hs, eq⟩

theorem starts_anchor {m : ℕ} (lengths : Counts m) (draws : List (Alignment m)) (H : Column m)
    (B : Alignment m) (h : Feasible lengths draws B)
    (init : ∀ A ∈ draws, ∃ T, A = H :: T ∧ H ∉ T) (hn : H.Nonempty)
    (hp : ∃ i, 0 < lengths i) :
    ∃ T, B = H :: T ∧ H ∉ T ∧ ∀ C ∈ T, ∃ D ∈ draws, C ∈ D := by
  obtain ⟨p, hp'⟩ := hn
  let zero : Counts m := fun _ => 0
  have pos : 0 < addColumn zero H p.1 := by
    simpa only [addColumn, zero, zero_add] using
      Finset.card_pos.mpr (show (H.filter fun q => q.1 = p.1).Nonempty from
        ⟨p, Finset.mem_filter.mpr ⟨hp', rfl⟩⟩)
  cases B with
  | nil =>
    obtain ⟨i, hi⟩ := hp
    have eq := congrArg List.length (h.1.2 i)
    simp [rowTrace] at eq
    omega
  | cons C T =>
    have first : C = H := by
      obtain ⟨D, hD, hs⟩ := h.2 (zero, addColumn zero C, C)
        (by rw [transitions]; exact List.mem_cons_self)
      obtain ⟨U, rfl, _⟩ := init D hD
      rw [transitions, List.mem_cons] at hs
      rcases hs with eq | htail
      · exact congrArg (fun s : Transition m => s.2.2) eq
      · have le : addColumn zero H p.1 ≤ 0 := (step_bound U _ _ htail).1 p.1
        exact (not_le.mpr pos le).elim
    subst C
    have tail (C : Column m) (hc : C ∈ T) : C ≠ H ∧ ∃ D ∈ draws, C ∈ D := by
      obtain ⟨s, hs, eq⟩ := step_of_column C T (addColumn zero H) hc
      have sp : 0 < s.1 p.1 := pos.trans_le ((step_bound T _ _ hs).1 p.1)
      obtain ⟨D, hD, hd⟩ := h.2 s (by rw [transitions]; exact List.mem_cons_of_mem _ hs)
      obtain ⟨U, rfl, hn⟩ := init D hD
      rw [transitions, List.mem_cons] at hd
      rcases hd with rfl | rest
      · exact (lt_irrefl 0 sp).elim
      · have mem : C ∈ U := eq ▸ (step_bound U _ _ rest).2
        exact ⟨fun e => hn (e ▸ mem), H :: U, hD, List.mem_cons_of_mem _ mem⟩
    exact ⟨T, rfl, fun hm => (tail H hm).1 rfl, fun C hc => (tail C hc).2⟩

end DecodingAttribution
