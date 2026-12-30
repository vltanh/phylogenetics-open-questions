module

public import Bicomb.Offspring

@[expose] public noncomputable section

namespace Bicomb

open scoped Classical

variable {c s x a b a' b' d : Labels} {t u t' u' h : Hierarchy}

/-- Orient the root split toward the child containing a proper clade. -/
theorem clade_fork (hb : Binary x h) (hc : c ∈ h) (hp : c ⊂ x) :
    ∃ a b t u, Binary a t ∧ Binary b u ∧ Disjoint a b ∧
      a ∪ b = x ∧ c ∈ t ∧ fork a b t u = h := by
  cases hb with
  | leaf i =>
    rw [Finset.mem_singleton] at hc
    exact (hp.2 hc.symm.subset).elim
  | node ht hu hd =>
    rcases Finset.mem_insert.mp hc with rfl | hc
    · exact (hp.2 (Finset.Subset.refl _)).elim
    rcases Finset.mem_union.mp hc with hc | hc
    · exact ⟨_,_,_,_,ht,hu,hd,rfl,hc,rfl⟩
    · exact ⟨_,_,_,_,hu,ht,hd.symm,Finset.union_comm _ _,hc,Shape.fork_comm _ _ _ _⟩

/-- The clade chooses the orientation uniquely. The restrictions recover the children. -/
theorem clade_fork_unique (ht : Binary a t) (hu : Binary b u) (hd : Disjoint a b)
    (ht' : Binary a' t') (hu' : Binary b' u') (hd' : Disjoint a' b')
    (hc : c ∈ t) (hc' : c ∈ t') (hx : a ∪ b = a' ∪ b')
    (he : fork a b t u = fork a' b' t' u') : a = a' ∧ t = t' ∧ u = u' := by
  have ha : a ∈ (fork a' b' t' u').filter (fun v => (a' ∪ b') \ v ∈ fork a' b' t' u') := by
    rw [← he, ← hx, complementary_fork ht hu hd]
    exact Finset.mem_insert_self _ _
  rw [complementary_fork ht' hu' hd', Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl
  · have hb : b = b' := by
      rw [← Finset.union_sdiff_cancel_left hd, hx, Finset.union_sdiff_cancel_left hd']
    subst b'
    obtain ⟨hl,hr⟩ := recover_children ht hu hd
    obtain ⟨hl',hr'⟩ := recover_children ht' hu' hd'
    rw [he] at hl hr
    exact ⟨rfl, hl.symm.trans hl', hr.symm.trans hr'⟩
  · obtain ⟨i, hi⟩ := cluster_nonempty ht hc
    exact (Finset.disjoint_left.mp hd' (Growth.below ht' hc' hi) (Growth.below ht hc hi)).elim

private theorem clade_decomposition (hs : s.Nonempty) (hd : Disjoint c s)
    (hb : Binary (c ∪ s) h) (hc : c ∈ h) :
    ∃ d : Labels, d ⊂ s ∧ ∃ t u : Hierarchy, Binary (c ∪ d) t ∧ c ∈ t ∧
      Binary (s \ d) u ∧ fork (c ∪ d) (s \ d) t u = h := by
  have hp : c ⊂ c ∪ s := by
    obtain ⟨i, hi⟩ := hs
    exact ⟨Finset.subset_union_left,
      fun he => Finset.disjoint_left.mp hd (he (Finset.mem_union_right _ hi)) hi⟩
  obtain ⟨a,b,t,u,ht,hu,hab,he,hct,he'⟩ := clade_fork hb hc hp
  have hca := Growth.below ht hct
  have hcb := Finset.disjoint_of_subset_left hca hab
  have hdb := Finset.disjoint_of_subset_left (Finset.sdiff_subset (t := c)) hab
  have hsum : (a \ c) ∪ b = s := by
    rw [← Finset.union_sdiff_cancel_left hd, ← he, Finset.union_sdiff_distrib,
      Finset.sdiff_eq_self_of_disjoint hcb.symm]
  have hs' : s \ (a \ c) = b := by rw [← hsum, Finset.union_sdiff_cancel_left hdb]
  refine ⟨a \ c, ⟨?_, ?_⟩, t, u, ?_⟩
  · rw [← hsum]
    exact Finset.subset_union_left
  · apply Finset.sdiff_nonempty.mp
    rw [hs']
    exact Shape.tips hu
  · rw [hs', Finset.union_sdiff_of_subset hca]
    exact ⟨ht,hct,hu,he'⟩

theorem clade_side_labels (hd : Disjoint c s) (hds : d ⊆ s) :
    Disjoint (c ∪ d) (s \ d) ∧ (c ∪ d) ∪ (s \ d) = c ∪ s := by
  refine ⟨Finset.disjoint_union_left.mpr
    ⟨Finset.disjoint_of_subset_right Finset.sdiff_subset hd, Finset.disjoint_sdiff⟩, ?_⟩
  rw [Finset.union_assoc, Finset.union_sdiff_of_subset hds]

/-- Split the sum by the extra labels in the root child that contains the clade. -/
theorem clade_fork_sum (hs : s.Nonempty) (hd : Disjoint c s) (f : Hierarchy → ℝ) :
    (∑ h ∈ (trees (c ∪ s)).filter (fun h => c ∈ h), f h) =
    ∑ d ∈ s.powerset.erase s, ∑ t ∈ (trees (c ∪ d)).filter (fun t => c ∈ t),
      ∑ u ∈ trees (s \ d), f (fork (c ∪ d) (s \ d) t u) := by
  let pairs (d : Labels) := ((trees (c ∪ d)).filter (fun t => c ∈ t)) ×ˢ trees (s \ d)
  let join (z : Σ _ : Labels, Hierarchy × Hierarchy) :=
    fork (c ∪ z.1) (s \ z.1) z.2.1 z.2.2
  have hm (d : Labels) (t u : Hierarchy) :
      (⟨d,(t,u)⟩ : Σ _ : Labels, Hierarchy × Hierarchy) ∈ (s.powerset.erase s).sigma pairs ↔
      d ⊂ s ∧ Binary (c ∪ d) t ∧ c ∈ t ∧ Binary (s \ d) u := by
    simp only [Finset.mem_sigma, Finset.mem_erase, Finset.mem_powerset, pairs, Finset.mem_product,
      Finset.mem_filter, mem_trees, Finset.ssubset_iff_subset_ne]
    tauto
  symm
  calc
    _ = ∑ z ∈ (s.powerset.erase s).sigma pairs, f (join z) := by
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun d _ => ?_
      dsimp only [pairs,join]
      rw [Finset.sum_product]
    _ = _ := by
      apply Finset.sum_bij (fun z _ => join z)
      · rintro ⟨d,t,u⟩ h
        obtain ⟨hds,ht,hct,hu⟩ := (hm d t u).mp h
        obtain ⟨hdis,he⟩ := clade_side_labels hd hds.1
        have hb := Binary.node ht hu hdis
        rw [he] at hb
        exact Finset.mem_filter.mpr ⟨mem_trees.mpr hb,
          Finset.mem_insert_of_mem (Finset.mem_union_left _ hct)⟩
      · rintro ⟨d,t,u⟩ h ⟨d',t',u'⟩ h' he
        obtain ⟨hds,ht,hct,hu⟩ := (hm d t u).mp h
        obtain ⟨hds',ht',hct',hu'⟩ := (hm d' t' u').mp h'
        obtain ⟨hdis,hx⟩ := clade_side_labels hd hds.1
        obtain ⟨hdis',hx'⟩ := clade_side_labels hd hds'.1
        obtain ⟨ha,rfl,rfl⟩ :=
          clade_fork_unique ht hu hdis ht' hu' hdis' hct hct' (hx.trans hx'.symm) he
        have he' := congrArg (fun y : Labels => y \ c) ha
        rw [Finset.union_sdiff_cancel_left (Finset.disjoint_of_subset_right hds.1 hd),
          Finset.union_sdiff_cancel_left (Finset.disjoint_of_subset_right hds'.1 hd)] at he'
        subst d'
        rfl
      · intro h hh
        obtain ⟨hh,hc⟩ := Finset.mem_filter.mp hh
        obtain ⟨d,hds,t,u,ht,hct,hu,he⟩ := clade_decomposition hs hd (mem_trees.mp hh) hc
        exact ⟨⟨d,t,u⟩,(hm d t u).mpr ⟨hds,ht,hct,hu⟩,he⟩
      · exact fun _ _ => rfl

end Bicomb
