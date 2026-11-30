import QuadraticConsensus.Covers

namespace QuadraticConsensus
variable {n m : ℕ}

/-- The explicit head and nonempty guards are redundant in Algorithm 3. -/
theorem parent_head_guards (d : Data n m) (hd : Valid d) {v p : Fin m}
    (hvp : below d v p) (hp : d.H p = d.S v) :
    d.H v = ∅ ∧ (d.H p).Nonempty := by
  have hn : (d.H p).Nonempty := by simpa only [hp] using hd.nonempty v
  refine ⟨?_,hn⟩
  rcases hvp.2 with ha | hb | hc
  · exact False.elim (nonempty_not_subset_disjoint (hd.nonempty v)
      ((S_subset_cluster d v).trans ha)
      (by simpa only [hp] using (Finset.Subset.refl (d.S v))) (hd.disjoint p))
  · apply Finset.eq_empty_iff_forall_not_mem.2
    intro x hx
    exact Finset.disjoint_left.1 (hd.disjoint v)
      (by simpa only [hp] using hb (H_subset_cluster d v hx)) hx
  · exact False.elim (nonempty_not_subset_disjoint (hd.nonempty v) hc.1
      (by simpa only [hp] using (Finset.Subset.refl (d.S v))) (hd.disjoint p))

theorem sourceArc_iff_literal (d : Data n m) (hd : Valid d) (u v : Fin m) :
    sourceArc d u v ↔ literalSourceArc d u v := by
  constructor
  · rintro (hc | ⟨_,p,hp,hu,hh,_,ho⟩)
    · exact Or.inl hc
    · exact Or.inr ⟨p,hp,hu,hh,ho⟩
  · rintro (hc | ⟨p,hp,hu,hh,ho⟩)
    · exact Or.inl hc
    · obtain ⟨hv,hn⟩ := parent_head_guards d hd hp.1 hh
      exact Or.inr ⟨hv,p,hp,hu,hh,hn,ho⟩

theorem strict_head_different (d : Data n m) (hd : Valid d) {h p u : Fin m}
    (hp : d.H p = d.S h) (hn : (d.H p).Nonempty) (hu : strictBelow d h u) :
    d.H u ≠ d.H p := by
  intro he
  exact nonempty_not_subset_disjoint hn
    (by simpa only [hp] using hu.2)
    (by simpa only [he] using (Finset.Subset.refl (d.H p))) (hd.disjoint u)

/-- An ancestor outside a fibre either contains the head strictly or has a
    strictly containing NC3 head below it. This proves the bridge without
    postulating a correspondence to an unspecified network. -/
theorem outside_lift (d : Data n m) (hd : Valid d) {h p u : Fin m}
    (hh : d.H h = ∅) (hp : d.H p = d.S h) (hn : (d.H p).Nonempty)
    (hpu : below d p u) (hne : d.H u ≠ d.H p) :
    strictBelow d h u ∨ ∃ k, strictBelow d h k ∧ below d k u := by
  have hhp := head_below d hd hh hp.symm hn
  rcases hpu.2 with ha | hb | hc
  · left
    refine ⟨below_trans d hd hhp hpu,?_⟩
    simpa only [←hp] using (H_subset_cluster d p).trans ha
  · obtain ⟨k,hkH,hkS,hku,_⟩ := second_head d hd hb
    right
    have hhk : h ≠ k := by
      intro he
      subst k
      exact hne (hkS.symm.trans hp.symm)
    have hsub : d.S h ⊆ d.S k := by
      simpa only [←hp,hkS] using (H_subset_cluster d p).trans hb
    refine ⟨k,⟨⟨hhk,Or.inl ?_⟩,hsub⟩,hku⟩
    simpa only [cluster,hh,Finset.union_empty] using hsub
  · exact False.elim (hne hc.2.2.1.symm)

/-- The source's first ancestor outside H is precisely the scan parent of
    (H,empty), including one-sided cycles. -/
theorem outsideNext_iff_next (d : Data n m) (hd : Valid d) {h p u : Fin m}
    (hh : d.H h = ∅) (hp : d.H p = d.S h) (hn : (d.H p).Nonempty) :
    outsideNext d p u ↔ next d h u := by
  constructor
  · intro ho
    have hhu : strictBelow d h u := by
      rcases outside_lift d hd hh hp hn ho.1 ho.2.1 with ha | ⟨k,hk,hku⟩
      · exact ha
      · exact False.elim (ho.2.2 k
          (fibre_below_head_ancestor d hd hh hp hn hk) hku
          (strict_head_different d hd hp hn hk))
    refine ⟨hhu,?_⟩
    intro r hhr hru
    exact ho.2.2 r (fibre_below_head_ancestor d hd hh hp hn hhr) hru.1
      (strict_head_different d hd hp hn hhr)
  · intro ht
    refine ⟨fibre_below_head_ancestor d hd hh hp hn ht.1,
      strict_head_different d hd hp hn ht.1,?_⟩
    intro r hpr hru hrH
    rcases outside_lift d hd hh hp hn hpr hrH with hhr | ⟨k,hhk,hkr⟩
    · exact ht.2 r hhr (strict_interval_upper d hd ht.1 hhr hru)
    · exact ht.2 k hhk (strict_interval_upper d hd ht.1 hhk
        (below_trans d hd hkr hru))

/-- Exact equality of the one-sided completion predicates. -/
theorem completion_iff (d : Data n m) (hd : Valid d) (hs : Sorted d)
    (u v : Fin m) :
    (d.H v = ∅ ∧ ∃ p, cover d v p ∧ (∀ q, cover d v q → q = p) ∧
      d.H p = d.S v ∧ (d.H p).Nonempty ∧ outsideNext d p u) ↔
    parent d hd v = some u ∧ (minima d hd v).card = 1 := by
  classical
  constructor
  · rintro ⟨hv,p,hvp,hunique,hp,hn,ho⟩
    have hh : isHead d v := ⟨hv,p,hp⟩
    have hpmin := (head_cover_iff d hd hh).1 hvp
    have hpM : p ∈ minima d hd v :=
      (minima_spec d hd hs v p).2 ⟨hv,hp,hpmin.2⟩
    have hle : (minima d hd v).card ≤ 1 := by
      apply Finset.card_le_one.2
      intro a ha b hb
      have hac := (head_cover_iff d hd hh).2 ((minima_spec d hd hs v a).1 ha).2
      have hbc := (head_cover_iff d hd hh).2 ((minima_spec d hd hs v b).1 hb).2
      exact (hunique a hac).trans (hunique b hbc).symm
    have hpos : 0 < (minima d hd v).card := Finset.card_pos.2 ⟨p,hpM⟩
    exact ⟨(parent_iff_next d hd hs v u).2
      ((outsideNext_iff_next d hd hv hp hn).1 ho),by omega⟩
  · rintro ⟨hpar,hcard⟩
    have hpos : 0 < (minima d hd v).card := by omega
    obtain ⟨p,hpM⟩ := Finset.card_pos.1 hpos
    have hh : isHead d v := (head_iff_minima_nonempty d hd hs v).2 ⟨p,hpM⟩
    obtain ⟨hv,hp,hmin⟩ := (minima_spec d hd hs v p).1 hpM
    refine ⟨hv,p,(head_cover_iff d hd hh).2 ⟨hp,hmin⟩,?_,hp,hmin.1,?_⟩
    · intro q hq
      have hqM : q ∈ minima d hd v := (minima_spec d hd hs v q).2
        ⟨hv,(head_cover_iff d hd hh).1 hq⟩
      exact Finset.card_le_one.1 (by omega : (minima d hd v).card ≤ 1) q hqM p hpM
    · exact (outsideNext_iff_next d hd hv hp hmin.1).2
        ((parent_iff_next d hd hs v u).1 hpar)

theorem fastArc_split (d : Data n m) (hd : Valid d) (u v : Fin m) :
    fastArc d hd u v ↔ fastHasse d hd u v ∨
      (parent d hd v = some u ∧ (minima d hd v).card = 1) := by
  classical
  constructor
  · rintro (hm | ⟨hp,hc⟩)
    · exact Or.inl (Or.inl hm)
    · by_cases he : (minima d hd v).card = 0
      · exact Or.inl (Or.inr ⟨Finset.card_eq_zero.1 he,hp⟩)
      · exact Or.inr ⟨hp,by omega⟩
  · rintro ((hm | ⟨he,hp⟩) | ⟨hp,hc⟩)
    · exact Or.inl hm
    · exact Or.inr ⟨hp,by simp only [he,Finset.card_empty]; omega⟩
    · exact Or.inr ⟨hp,by omega⟩

/-- Main graph theorem: the directed adjacency output is literally the source
    canonical compressed-network adjacency, on the same labelled vertices. -/
theorem fastArc_iff_sourceArc (d : Data n m) (hd : Valid d) (hs : Sorted d)
    (u v : Fin m) : fastArc d hd u v ↔ sourceArc d u v := by
  rw [fastArc_split,sourceArc,fastHasse_iff_cover d hd hs,
    completion_iff d hd hs]

theorem exact_directed_graph (d : Data n m) (hd : Valid d) (hs : Sorted d) :
    fastArc d hd = sourceArc d := by
  funext u v
  exact propext (fastArc_iff_sourceArc d hd hs u v)

theorem exact_source_algorithm3 (d : Data n m) (hd : Valid d) (hs : Sorted d) :
    fastArc d hd = literalSourceArc d := by
  funext u v
  exact propext ((fastArc_iff_sourceArc d hd hs u v).trans
    (sourceArc_iff_literal d hd u v))

end QuadraticConsensus
