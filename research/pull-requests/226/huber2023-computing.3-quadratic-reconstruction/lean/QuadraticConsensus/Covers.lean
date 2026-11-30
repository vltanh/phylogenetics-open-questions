import QuadraticConsensus.Scan

namespace QuadraticConsensus
variable {n m : ℕ}

theorem below_strict_or_second (d : Data n m) {p q : Fin m} (hpq : below d p q) :
    strictBelow d p q ∨ cluster d p ⊆ d.H q := by
  rcases hpq.2 with ha | hb | hc
  · exact Or.inl ⟨hpq,(S_subset_cluster d p).trans ha⟩
  · exact Or.inr hb
  · exact Or.inl ⟨hpq,hc.1⟩

/-- The NC3 head separates every second-clause comparison. -/
theorem second_head (d : Data n m) (hd : Valid d) {p q : Fin m}
    (hpq : cluster d p ⊆ d.H q) :
    ∃ h, d.H h = ∅ ∧ d.S h = d.H q ∧ below d h q ∧
      (p = h ∨ strictBelow d p h) := by
  have hq : (d.H q).Nonempty := by
    obtain ⟨x,hx⟩ := hd.nonempty p
    exact ⟨x,hpq (S_subset_cluster d p hx)⟩
  obtain ⟨h,hS,hH⟩ := hd.nc3 q hq
  refine ⟨h,hH,hS,head_below d hd hH hS hq,?_⟩
  by_cases he : p = h
  · exact Or.inl he
  · exact Or.inr ⟨⟨he,Or.inl (by simpa only [hS] using hpq)⟩,
      (by simpa only [hS] using (S_subset_cluster d p).trans hpq)⟩

/-- Every member of a fibre is below every strict-set ancestor of its head. -/
theorem fibre_below_head_ancestor (d : Data n m) (hd : Valid d)
    {h p u : Fin m} (hh : d.H h = ∅) (hp : d.H p = d.S h)
    (hn : (d.H p).Nonempty) (hu : strictBelow d h u) : below d p u := by
  have hsub : d.H p ⊆ d.S u := by simpa only [hp] using hu.2
  have hne : p ≠ u := by
    intro he
    subst u
    exact nonempty_not_subset_disjoint hn hsub (Finset.Subset.refl _) (hd.disjoint p)
  rcases pair_cases d hd hne with hpu | hup | hdis | hsame
  · exact hpu
  · rcases hup.2 with ha | hb | hc
    · exact False.elim (nonempty_not_subset_disjoint hn
        (hsub.trans (S_subset_cluster d u) |>.trans ha)
        (Finset.Subset.refl _) (hd.disjoint p))
    · have hur : rawLT d u h := Or.inl (by simpa only [hp] using hb)
      exact False.elim (hu.1.1 (raw_antisymm d hd hu.1.2 hur))
    · exact False.elim (nonempty_not_subset_disjoint hn hsub
        (by simpa only [hc.2.2.1] using (Finset.Subset.refl (d.H p))) (hd.disjoint u))
  · obtain ⟨x,hx⟩ := hn
    exact False.elim (Finset.disjoint_left.1 hdis
      (H_subset_cluster d p hx) (S_subset_cluster d u (hsub hx)))
  · exact False.elim (nonempty_not_subset_disjoint hn hsub
      (by simpa only [hsame.2.1] using (Finset.Subset.refl (d.H u))) (hd.disjoint u))

theorem strict_interval_upper (d : Data n m) (hd : Valid d) {p r q : Fin m}
    (hpq : strictBelow d p q) (hpr : strictBelow d p r) (hrq : below d r q) :
    strictBelow d r q := by
  obtain ⟨x,hx⟩ := hd.nonempty p
  exact below_shared_is_strict d hd hrq (hpr.2 hx) (hpq.2 hx)

theorem cover_second_is_head (d : Data n m) (hd : Valid d) {p q : Fin m}
    (hc : cover d p q) (hb : cluster d p ⊆ d.H q) :
    d.H p = ∅ ∧ d.S p = d.H q := by
  obtain ⟨h,hH,hS,hhq,he | hph⟩ := second_head d hd hb
  · subst p
    exact ⟨hH,hS⟩
  · exact False.elim (hc.2 h hph.1 hhq)

/-- The complete cover characterization at a reticulation head. -/
theorem head_cover_iff (d : Data n m) (hd : Valid d) {h p : Fin m}
    (hh : isHead d h) :
    cover d h p ↔ d.H p = d.S h ∧ fibreMinimal d p := by
  constructor
  · intro hc
    have hp : d.H p = d.S h := by
      rcases below_strict_or_second d hc.1 with ha | hb
      · obtain ⟨r,hr⟩ := hh.2
        have hn : (d.H r).Nonempty := by simpa only [hr] using hd.nonempty h
        exact False.elim (hc.2 r
          (head_below d hd hh.1 hr.symm hn)
          (fibre_below_head_ancestor d hd hh.1 hr hn ha))
      · exact (cover_second_is_head d hd hc hb).2.symm
    have hn : (d.H p).Nonempty := by simpa only [hp] using hd.nonempty h
    refine ⟨hp,hn,?_⟩
    intro q hq hqp
    exact hc.2 q (head_below d hd hh.1 (hp.symm.trans hq.symm)
      (by simpa only [hq] using hn)) hqp.1
  · rintro ⟨hp,hmin⟩
    refine ⟨head_below d hd hh.1 hp.symm hmin.1,?_⟩
    intro r hhr hrp
    have hi := head_interval d hd hh.1 hp.symm hmin.1 hhr hrp
    exact hmin.2 r hi.1 ⟨hrp,hi.2.1⟩

/-- Elsewhere the scan parent is exactly the Hasse parent. -/
theorem nonhead_cover_iff (d : Data n m) (hd : Valid d) {p q : Fin m}
    (hp : ¬ isHead d p) : cover d p q ↔ next d p q := by
  constructor
  · intro hc
    have ha : strictBelow d p q := by
      rcases below_strict_or_second d hc.1 with ha | hb
      · exact ha
      · obtain ⟨hH,hS⟩ := cover_second_is_head d hd hc hb
        exact False.elim (hp ⟨hH,q,hS.symm⟩)
    exact ⟨ha,fun r hpr hrq => hc.2 r hpr.1 hrq.1⟩
  · intro hn
    refine ⟨hn.1.1,?_⟩
    intro r hpr hrq
    rcases below_strict_or_second d hpr with ha | hb
    · exact hn.2 r ha (strict_interval_upper d hd hn.1 ha hrq)
    · obtain ⟨h,hH,hS,hhr,he | hph⟩ := second_head d hd hb
      · subst p
        exact hp ⟨hH,r,hS.symm⟩
      · have hhq := below_trans d hd hhr hrq
        exact hn.2 h hph (strict_interval_upper d hd hn.1 hph hhq)

/-- Equality of the actual Hasse edge relation, with the ancestor first. -/
theorem fastHasse_iff_cover (d : Data n m) (hd : Valid d) (hs : Sorted d)
    (u v : Fin m) : fastHasse d hd u v ↔ cover d v u := by
  classical
  by_cases hh : isHead d v
  · have hn := (head_iff_minima_nonempty d hd hs v).1 hh
    have he : minima d hd v ≠ ∅ := Finset.nonempty_iff_ne_empty.1 hn
    simp only [fastHasse,he,false_and,or_false]
    rw [head_cover_iff d hd hh,minima_spec d hd hs v u]
    constructor
    · intro h; exact h.2
    · intro h; exact ⟨hh.1,h⟩
  · have he : minima d hd v = ∅ := by
      by_contra he
      exact hh ((head_iff_minima_nonempty d hd hs v).2
        (Finset.nonempty_iff_ne_empty.2 he))
    simp only [fastHasse,he,Finset.not_mem_empty,false_or,true_and]
    exact (parent_iff_next d hd hs v u).trans (nonhead_cover_iff d hd hh).symm

end QuadraticConsensus
