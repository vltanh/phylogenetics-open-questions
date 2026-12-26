import RFEnvelopes.Accounting
namespace RFEnvelopes.Tree
variable {α : Type*} [DecidableEq α]

private theorem top_leaf_mem_left (x : α) (t : Tree α) (A : Finset α)
    (hA : A ⊆ (fork (leaf x) t).labels)
    (hz : (fork (leaf x) t).rootDepth A = 0) : x ∈ A := by
  by_contra hn
  have ht : A ⊆ t.labels := by
    intro a ha
    have hm := hA ha
    simp only [labels, Finset.mem_union, Finset.mem_singleton] at hm
    rcases hm with rfl | hm
    · exact False.elim (hn ha)
    · exact hm
  simp only [rootDepth, labels, if_pos ht] at hz
  split_ifs at hz <;> omega

private theorem top_leaf_mem_right (x : α) (t : Tree α) (A : Finset α)
    (hA : A ⊆ (fork t (leaf x)).labels)
    (hz : (fork t (leaf x)).rootDepth A = 0) : x ∈ A := by
  by_contra hn
  have ht : A ⊆ t.labels := by
    intro a ha
    have hm := hA ha
    simp only [labels, Finset.mem_union, Finset.mem_singleton] at hm
    rcases hm with hm | rfl
    · exact hm
    · exact False.elim (hn ha)
  simp [rootDepth, ht] at hz

private theorem cat_zero_depth_overlap (s : Tree α) (hc : s.Caterpillar)
    (hn : 2 ≤ s.size) (A B : Finset α) (ha : A ⊆ s.labels) (hb : B ⊆ s.labels)
    (hA : s.rootDepth A = 0) (hB : s.rootDepth B = 0) : ¬ Disjoint A B := by
  cases s with
  | leaf => simp [size] at hn
  | fork l r =>
      rcases hc with ⟨_, _, hleaf⟩
      rcases hleaf with hl | hr
      · cases l with
        | leaf x =>
            have hxa := top_leaf_mem_left x r A ha hA
            have hxb := top_leaf_mem_left x r B hb hB
            exact fun h => disjoint_not_mem h hxa hxb
        | fork => simp [internal] at hl
      · cases r with
        | leaf x =>
            have hxa := top_leaf_mem_right x l A ha hA
            have hxb := top_leaf_mem_right x l B hb hB
            exact fun h => disjoint_not_mem h hxa hxb
        | fork => simp [internal] at hr

theorem spanning_cat_no_double (s g : Tree α) (hc : s.Caterpillar)
    (hn : 2 ≤ s.size) (hg : g.Good) (hsub : g.labels ⊆ s.labels)
    (hspan : RootSpanning s g) : doubleDup s g = 0 := by
  induction g with
  | leaf => rfl
  | fork l r il ir =>
      rcases hg with ⟨gl, gr, hd⟩
      rcases hspan with ⟨hz, sl, sr⟩
      have hL : l.labels ⊆ s.labels := Finset.subset_union_left.trans hsub
      have hR : r.labels ⊆ s.labels := Finset.subset_union_right.trans hsub
      have bl := il gl hL sl
      have br := ir gr hR sr
      have hnot : ¬(s.rootDepth l.labels = s.rootDepth (l.labels ∪ r.labels) ∧
          s.rootDepth r.labels = s.rootDepth (l.labels ∪ r.labels)) := by
        rintro ⟨el, er⟩
        have hzl : s.rootDepth l.labels = 0 := el.trans hz
        have hzr : s.rootDepth r.labels = 0 := er.trans hz
        exact cat_zero_depth_overlap s hc hn _ _ hL hR hzl hzr hd
      simp [doubleDup, bl, br, hnot]

theorem component_max_counts (c : Component α)
    (h : c.species.Caterpillar ∧ RootSpanning c.species c.gene) :
    doubleDup c.species c.gene = 0 ∧
    duplicates c.species c.gene = c.gene.size - 2 ∧
    oneDup c.species c.gene = c.gene.size - 2 := by
  have hn : 2 ≤ c.species.size := by rw [← same_size _ _ c.same]; exact c.nontrivial
  have ht := spanning_cat_no_double c.species c.gene h.1 hn c.same.1
    (by rw [c.same.2.2]) h.2
  have he := equalEdges_exact c.species c.gene c.same.2.1 c.same.1
    (by rw [c.same.2.2]) h.2 c.nontrivial
  have ha := event_accounting c.species c.gene
  exact ⟨ht, by omega, by omega⟩

theorem component_C_eq_iff (c : Component α) :
    2 * crossings c.species c.gene =
      (c.gene.size : ℤ)^2 - c.gene.size - 2 ↔
    c.species.Caterpillar ∧ RootSpanning c.species c.gene := by
  have hm := component_M_bound c
  have hid := (derived_score_identities c.species c.gene).1
  have ht : (0 : ℤ) ≤ doubleDup c.species c.gene := by positivity
  constructor
  · intro h
    apply (component_M_eq_iff c).mp
    omega
  · intro h
    have he := (component_M_eq_iff c).mpr h
    have hz := (component_max_counts c h).1
    simp only [hz, Nat.cast_zero, add_zero] at hid
    omega

theorem component_L_eq_iff (c : Component α) :
    2 * loss c.species c.gene =
      (c.gene.size : ℤ)^2 + c.gene.size - 6 ↔
    c.species.Caterpillar ∧ RootSpanning c.species c.gene := by
  have hm := component_M_bound c
  have he := equalEdges_bound c.species c.gene c.same.2.1 c.same.1
    (by rw [c.same.2.2]) c.nontrivial
  have ha := event_accounting c.species c.gene
  have ho : (oneDup c.species c.gene : ℤ) ≤ c.gene.size - 2 := by
    have hn := c.nontrivial
    omega
  constructor
  · intro h
    apply (component_M_eq_iff c).mp
    unfold loss at h
    omega
  · intro h
    have hm' := (component_M_eq_iff c).mpr h
    have hc := (component_max_counts c h).2.2
    have hcz : (oneDup c.species c.gene : ℤ) = c.gene.size - 2 := by
      have hn := c.nontrivial
      omega
    unfold loss
    omega
end RFEnvelopes.Tree
