import QuadraticConsensus.Defs

namespace QuadraticConsensus
variable {n m : ℕ}

theorem S_subset_cluster (d : Data n m) (v : Fin m) : d.S v ⊆ cluster d v := Finset.subset_union_left
theorem H_subset_cluster (d : Data n m) (v : Fin m) : d.H v ⊆ cluster d v := Finset.subset_union_right

theorem nonempty_not_subset_disjoint {a b c : Finset (Fin n)}
    (ha : a.Nonempty) (hab : a ⊆ b) (hac : a ⊆ c) (hbc : Disjoint b c) : False := by
  obtain ⟨x,hx⟩ := ha
  exact Finset.disjoint_left.1 hbc (hab hx) (hac hx)

theorem raw_mono_cluster (d : Data n m) {u v : Fin m} (h : rawLT d u v) : cluster d u ⊆ cluster d v := by
  rcases h with h | h | ⟨hs,_,hh,_⟩
  · exact h.trans (S_subset_cluster d v)
  · exact h.trans (H_subset_cluster d v)
  · apply Finset.union_subset
    · exact hs.trans (S_subset_cluster d v)
    · simpa only [hh] using H_subset_cluster d v

theorem raw_trans (d : Data n m) {u v w : Fin m} (huv : rawLT d u v) (hvw : rawLT d v w) : rawLT d u w := by
  rcases hvw with h | h | ⟨hs,hn,hh,he⟩
  · exact Or.inl ((raw_mono_cluster d huv).trans h)
  · exact Or.inr (Or.inl ((raw_mono_cluster d huv).trans h))
  · rcases huv with h | h | ⟨ha,han,hb,hbe⟩
    · exact Or.inl (h.trans hs)
    · exact Or.inr (Or.inl (by simpa only [←hh] using h))
    · refine Or.inr (Or.inr ⟨ha.trans hs,?_,hb.trans hh,hbe⟩)
      intro huw
      apply han
      exact Finset.Subset.antisymm ha (by simpa only [←huw] using hs)

theorem raw_self_empty (d : Data n m) (hd : Valid d) {u : Fin m} (h : rawLT d u u) : d.H u = ∅ := by
  rcases h with h | h | ⟨_,hn,_,_⟩
  · apply Finset.eq_empty_iff_forall_not_mem.2
    intro x hx
    exact Finset.disjoint_left.1 (hd.disjoint u) (h (Finset.mem_union_right _ hx)) hx
  · exact False.elim (nonempty_not_subset_disjoint (hd.nonempty u)
      (fun _ hx => hx) ((S_subset_cluster d u).trans h) (hd.disjoint u))
  · exact False.elim (hn rfl)

theorem raw_antisymm (d : Data n m) (hd : Valid d) {u v : Fin m} (h : rawLT d u v) (g : rawLT d v u) : u = v := by
  have hu := raw_self_empty d hd (raw_trans d h g)
  have hv := raw_self_empty d hd (raw_trans d g h)
  have huv : d.S u ⊆ d.S v := by
    have hc := raw_mono_cluster d h
    simpa only [cluster,hu,hv,Finset.union_empty] using hc
  have hvu : d.S v ⊆ d.S u := by
    have hc := raw_mono_cluster d g
    simpa only [cluster,hu,hv,Finset.union_empty] using hc
  exact hd.separate u v (Finset.Subset.antisymm huv hvu) (hu.trans hv.symm)

theorem below_trans (d : Data n m) (hd : Valid d) {u v w : Fin m} (h : below d u v) (g : below d v w) : below d u w := by
  refine ⟨?_,raw_trans d h.2 g.2⟩
  intro huw
  subst w
  exact h.1 (raw_antisymm d hd h.2 g.2)

theorem below_asymm (d : Data n m) (hd : Valid d) {u v : Fin m} (h : below d u v) : ¬ below d v u := by
  intro g
  exact h.1 (raw_antisymm d hd h.2 g.2)

theorem pair_cases (d : Data n m) (hd : Valid d) {u v : Fin m} (h : u ≠ v) :
    below d u v ∨ below d v u ∨ Disjoint (cluster d u) (cluster d v) ∨
      (Disjoint (d.S u) (d.S v) ∧ d.H u = d.H v ∧ (d.H u).Nonempty) := by
  rcases hd.nc4 u v h with h | h | h | h
  · exact Or.inl h.1
  · exact Or.inr (Or.inl h.1)
  · exact Or.inr (Or.inr (Or.inl h.1))
  · exact Or.inr (Or.inr (Or.inr h.1))

theorem shared_strict_comparable (d : Data n m) (hd : Valid d) {u v : Fin m} {x : Fin n}
    (hu : x ∈ d.S u) (hv : x ∈ d.S v) (hne : u ≠ v) :
    below d u v ∨ below d v u := by
  rcases pair_cases d hd hne with h | h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exact False.elim (Finset.disjoint_left.1 h (S_subset_cluster d u hu) (S_subset_cluster d v hv))
  · exact False.elim (Finset.disjoint_left.1 h.1 hu hv)

theorem below_shared_is_strict (d : Data n m) (hd : Valid d) {u v : Fin m} {x : Fin n}
    (h : below d u v) (hu : x ∈ d.S u) (hv : x ∈ d.S v) : strictBelow d u v := by
  refine ⟨h,?_⟩
  rcases h.2 with hs | hs | hs
  · exact (S_subset_cluster d u).trans hs
  · exact False.elim (Finset.disjoint_left.1 (hd.disjoint v) hv (hs (S_subset_cluster d u hu)))
  · exact hs.1

theorem below_sameH_strict (d : Data n m) (hd : Valid d) {u v : Fin m} (h : below d u v)
    (hh : d.H u = d.H v) (he : (d.H u).Nonempty) :
    d.S u ⊆ d.S v ∧ d.S u ≠ d.S v := by
  rcases h.2 with ha | hb | hc
  · have hsub : d.H u ⊆ d.S v := (H_subset_cluster d u).trans ha
    exact False.elim (nonempty_not_subset_disjoint he hsub
      (by simpa only [hh] using (Finset.Subset.refl (d.H v))) (hd.disjoint v))
  · exact False.elim (nonempty_not_subset_disjoint (hd.nonempty u)
      (fun _ hx => hx) (by simpa only [←hh] using (S_subset_cluster d u).trans hb) (hd.disjoint u))
  · exact ⟨hc.1,hc.2.1⟩

theorem strict_key_less (d : Data n m) (hd : Valid d) {u v : Fin m} (h : strictBelow d u v) : keyLess d u v := by
  by_cases hs : d.S u = d.S v
  · right
    refine ⟨congrArg Finset.card hs,?_⟩
    have hu : d.H u = ∅ := by
      rcases h.1.2 with ha | hb | hc
      · apply Finset.eq_empty_iff_forall_not_mem.2
        intro x hx
        exact Finset.disjoint_left.1 (hd.disjoint u)
          (by simpa only [←hs] using ha (H_subset_cluster d u hx)) hx
      · exact False.elim (nonempty_not_subset_disjoint (hd.nonempty u) h.2
          ((S_subset_cluster d u).trans hb) (hd.disjoint v))
      · exact False.elim (hc.2.1 hs)
    have hv : d.H v ≠ ∅ := by
      intro hv
      exact h.1.1 (hd.separate u v hs (hu.trans hv.symm))
    rw [hu,Finset.card_empty]
    exact Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hv)
  · left
    exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨h.2,hs⟩)

theorem strict_index (d : Data n m) (hd : Valid d) {u v : Fin m} (hs : Sorted d) (h : strictBelow d u v) : v.val < u.val := by
  have hk := strict_key_less d hd h
  by_contra hh
  have hne : u.val ≠ v.val := fun he => h.1.1 (Fin.ext he)
  have huv : u.val < v.val := by omega
  have ho := hs u v huv
  dsimp [keyLE,keyLess] at hk ho
  omega

theorem shared_index_strict (d : Data n m) (hd : Valid d) {u v : Fin m} {x : Fin n} (hs : Sorted d)
    (hu : x ∈ d.S u) (hv : x ∈ d.S v) (hvu : v.val < u.val) : strictBelow d u v := by
  have hne : u ≠ v := by intro he; subst v; omega
  rcases shared_strict_comparable d hd hu hv hne with h | h
  · exact below_shared_is_strict d hd h hu hv
  · have hi := strict_index d hd hs (below_shared_is_strict d hd h hv hu)
    omega

theorem head_below (d : Data n m) (hd : Valid d) {h p : Fin m} (hh : d.H h = ∅) (hs : d.S h = d.H p)
    (hp : (d.H p).Nonempty) : below d h p := by
  refine ⟨?_,Or.inr (Or.inl ?_)⟩
  · intro he; subst p
    simpa only [hh,Finset.not_nonempty_empty] using hp
  · simp only [cluster,hh,Finset.union_empty,hs]
    exact Finset.Subset.refl _

/-- An interval between a fibre head and a member stays in that fibre. -/
theorem head_interval (d : Data n m) (hd : Valid d) {h p r : Fin m} (hh : d.H h = ∅) (hs : d.S h = d.H p)
    (hp : (d.H p).Nonempty) (hhr : below d h r) (hrp : below d r p) :
    d.H r = d.H p ∧ d.S r ⊆ d.S p ∧ d.S r ≠ d.S p := by
  have hhc : cluster d h = d.H p := by simp [cluster,hh,hs]
  have hsub : d.H p ⊆ cluster d r := by simpa only [hhc] using raw_mono_cluster d hhr.2
  rcases hrp.2 with ha | hb | hc
  · exact False.elim (nonempty_not_subset_disjoint hp (hsub.trans ha)
      (Finset.Subset.refl _) (hd.disjoint p))
  · have he : cluster d r = d.H p := Finset.Subset.antisymm hb hsub
    have hg : rawLT d r h := Or.inl (by simpa only [hs] using hb)
    exact False.elim (hhr.1 (raw_antisymm d hd hhr.2 hg))
  · exact ⟨hc.2.2.1,hc.1,hc.2.1⟩

/-- An interval inside a nonempty-H fibre cannot leave that fibre. -/
theorem fibre_interval (d : Data n m) (hd : Valid d) {p q r : Fin m} (hh : d.H p = d.H q)
    (hp : (d.H p).Nonempty) (hpr : below d p r) (hrq : below d r q) :
    d.H r = d.H q := by
  obtain ⟨h,hS,hH⟩ := hd.nc3 p hp
  have hhp := head_below d hd hH hS hp
  have hhr := below_trans d hd hhp hpr
  exact (head_interval d hd hH (hS.trans hh) (by simpa only [←hh] using hp) hhr hrq).1

end QuadraticConsensus
