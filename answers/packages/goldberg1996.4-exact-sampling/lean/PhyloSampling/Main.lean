module

public import PhyloSampling.Definitions

public section

open scoped BigOperators

namespace PhyloSampling

/-- A state component either contains the root or has one incoming state change. -/
theorem components_from_entries {n k r : ℕ} (profile : Profile n k r)
    (root : Fin n) (parent : ParentMap n) (hp : rootConnected root parent)
    (j : Fin k) (s : Fin r) (chosen : Finset (Fin n))
    (hchosen : componentRepresentatives profile parent j s chosen) :
    chosen.card = (if profile root j = s then 1 else 0) + incomingCount profile parent j s := by
  classical
  let state (x : Fin n) := profile x j = s
  let next (x : Fin n) := if state (parent x) then parent x else x
  let adj := undirectedSameState profile parent j s
  have reaches (a : Fin n) (time : ℕ) (hr : (parent^[time]) a = root) (ha : state a) :
      ∃ x, state x ∧ next x = x ∧ Relation.ReflTransGen adj a x ∧
        ∃ t, (next^[t]) a = x := by
    induction time generalizing a with
    | zero =>
      change a = root at hr
      subst a
      exact ⟨root, ha, by simp [next, hp.1], .refl, 0, rfl⟩
    | succ time ih =>
      by_cases hn : state (parent a)
      · rw [Function.iterate_succ_apply] at hr
        obtain ⟨x, hx, hfix, hw, t, ht⟩ := ih _ hr hn
        refine ⟨x, hx, hfix, hw.head ?_, t + 1, ?_⟩
        · exact ⟨Or.inr rfl, ha, hn⟩
        · simpa [Function.iterate_succ_apply, next, hn] using ht
      · exact ⟨a, ha, by simp [next, hn], .refl, 0, rfl⟩
  have htop (a : Fin n) (ha : state a) :
      ∃ x, state x ∧ next x = x ∧ Relation.ReflTransGen adj a x ∧
        ∃ t, (next^[t]) a = x := by
    obtain ⟨t, _, ht⟩ := hp.2 a
    exact reaches a t ht ha
  let top (a : Fin n) : Fin n := if ha : state a then (htop a ha).choose else a
  have top_spec (a : Fin n) (ha : state a) :
      state (top a) ∧ next (top a) = top a ∧ Relation.ReflTransGen adj a (top a) ∧
        ∃ t, (next^[t]) a = top a := by
    simpa only [top, dite_eq_left ha] using (htop a ha).choose_spec
  have unique (a b c : Fin n) (hb : next b = b) (hc : next c = c)
      (hreachB : ∃ t, (next^[t]) a = b) (hreachC : ∃ t, (next^[t]) a = c) : b = c := by
    obtain ⟨B, hB⟩ := hreachB
    obtain ⟨C, hC⟩ := hreachC
    have eqB : (next^[C+B]) a = b := by
      rw [Function.iterate_add_apply, hB, Function.iterate_fixed hb]
    have eqC : (next^[B+C]) a = c := by
      rw [Function.iterate_add_apply, hC, Function.iterate_fixed hc]
    rw [Nat.add_comm] at eqC
    exact eqB.symm.trans eqC
  have same_of_parent (a b : Fin n) (ha : state a) (hb : state b)
      (hab : parent a = b) : top a = top b := by
    apply unique a (top a) (top b) (top_spec a ha).2.1 (top_spec b hb).2.1
      (top_spec a ha).2.2.2
    obtain ⟨t, ht⟩ := (top_spec b hb).2.2.2
    refine ⟨t+1, ?_⟩
    rwa [Function.iterate_succ_apply, show next a = b by simp [next, hab, hb]]
  have same_of_adj (a b : Fin n) (h : adj a b) : top a = top b := by
    rcases h with ⟨hab | hab, ha, hb⟩
    · exact (same_of_parent b a hb ha hab).symm
    · exact same_of_parent a b ha hb hab
  have same_of_path (a b : Fin n) (hr : Relation.ReflTransGen adj a b) : top a = top b := by
    induction hr with
    | refl => rfl
    | tail _ hab ih => exact ih.trans (same_of_adj _ _ hab)
  have reverse (a b : Fin n) (hr : Relation.ReflTransGen adj a b) :
      Relation.ReflTransGen adj b a := by
    induction hr with
    | refl => exact .refl
    | tail _ hab ih =>
      exact ih.head ⟨hab.1.symm, hab.2.2, hab.2.1⟩
  let entries := Finset.univ.filter (fun a => state a ∧ next a = a)
  have cover : chosen.card = entries.card := by
    refine Finset.card_bij (fun a _ => top a) ?_ ?_ ?_
    · intro a ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (top_spec a (hchosen.1 a ha)).1,
        (top_spec a (hchosen.1 a ha)).2.1⟩
    · intro a ha b hb he
      have ha' := (top_spec a (hchosen.1 a ha)).2.2.1
      have hb' := (top_spec b (hchosen.1 b hb)).2.2.1
      have hb'' : Relation.ReflTransGen adj b (top a) := he.symm ▸ hb'
      have hab : Relation.ReflTransGen adj a b := ha'.trans (reverse b (top a) hb'')
      exact (hchosen.2 a (hchosen.1 a ha)).unique ⟨ha, .refl⟩ ⟨hb, hab⟩
    · intro b hb
      obtain ⟨_, hs, hf⟩ := Finset.mem_filter.mp hb
      obtain ⟨a, ⟨ha, hp⟩, _⟩ := hchosen.2 b hs
      refine ⟨a, ha, (same_of_path b a hp).symm.trans ?_⟩
      exact unique b (top b) b (top_spec b hs).2.1 hf (top_spec b hs).2.2.2 ⟨0, rfl⟩
  have loop_iff (a : Fin n) (ha : parent a = a) : a = root := by
    obtain ⟨t, _, ht⟩ := hp.2 a
    simpa [Function.iterate_fixed ha] using ht
  have entries_iff (a : Fin n) :
      a ∈ entries ↔ (a = root ∧ state root) ∨ enters profile parent j s a := by
    simp only [entries, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hs, hf⟩
      by_cases hpa : state (parent a)
      · have eq : parent a = a := by simpa [next, hpa] using hf
        have ar := loop_iff a eq
        exact Or.inl ⟨ar, ar ▸ hs⟩
      · exact Or.inr ⟨hpa, hs⟩
    · rintro (⟨rfl, hs⟩ | ⟨hpa, hs⟩)
      · exact ⟨hs, by simp [next, hp.1]⟩
      · exact ⟨hs, by simp [next, state, hpa]⟩
  rw [cover]
  unfold incomingCount
  by_cases hr : state root
  · have rootAbsent : root ∉ Finset.univ.filter (enters profile parent j s) := by
      simp [enters, hp.1]
    have eq : entries = insert root (Finset.univ.filter (enters profile parent j s)) := by
      ext a
      simp [entries_iff, hr]
    rw [eq, Finset.card_insert_of_notMem rootAbsent]
    simp [state] at hr
    simp [hr, Nat.add_comm]
  · have eq : entries = Finset.univ.filter (enters profile parent j s) := by
      ext a
      simp [entries_iff, hr]
    simp [state] at hr
    simp [eq, hr]

/-- Fixing the next parent partitions every cap or exact-profile subensemble. -/
theorem parent_partition {n : ℕ} (allowed : Admission n) (root v : Fin n) (h : v ≠ root)
    (valid : ParentMap n → Prop) [DecidablePred valid] :
    ((histories root allowed).filter valid).card =
      ∑ u, ((histories root (fixParent allowed v u)).filter valid).card := by
  classical
  have fiber (u : Fin n) :
      ((histories root (fixParent allowed v u)).filter valid) =
        (((histories root allowed).filter valid).filter fun p => p v = u) := by
    ext p
    simp only [histories, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨hp, ha⟩, hv⟩
      have hEq : p v = u := by
        by_contra hn
        simpa [fixParent, hn] using ha v h
      refine ⟨⟨⟨hp, ?_⟩, hv⟩, hEq⟩
      intro w hw
      by_cases he : w = v <;> simpa [fixParent, he, hEq] using ha w hw
    · rintro ⟨⟨⟨hp, ha⟩, hv⟩, hEq⟩
      refine ⟨⟨hp, ?_⟩, hv⟩
      intro w hw
      by_cases he : w = v <;> simpa [fixParent, he, hEq] using ha w hw
  simp_rw [fiber]
  exact Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)

theorem completion_path_probability (count : ℕ → ℚ) (steps : ℕ)
    (positive : ∀ i ≤ steps, 0 < count i) :
    (∏ i ∈ Finset.range steps, count (i+1) / count i) = count steps / count 0 := by
  induction steps with
  | zero => simp [ne_of_gt (positive 0 (by omega))]
  | succ m ih =>
    rw [Finset.prod_range_succ, ih (fun i hi => positive i (by omega))]
    have h0 : count 0 ≠ 0 := ne_of_gt (positive 0 (by omega))
    have hm : count m ≠ 0 := ne_of_gt (positive m (by omega))
    field_simp

end PhyloSampling
