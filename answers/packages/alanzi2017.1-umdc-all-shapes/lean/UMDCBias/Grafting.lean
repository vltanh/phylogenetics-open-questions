import UMDCBias.RootMovement

namespace UMDCBias
namespace Tree
variable {α β : Type*} [DecidableEq α] [DecidableEq β]

lemma valid_node_comm {a b : Tree α} (h : (node a b).Valid) : (node b a).Valid :=
  ⟨h.2.1, h.1, h.2.2.symm⟩

lemma valid_rotation {a b c : Tree α} (h : (node (node a b) c).Valid) :
    (node a (node b c)).Valid := by
  obtain ⟨hab, hc, hd⟩ := h
  have hac := (Finset.disjoint_union_left.mp hd).1
  have hbc := (Finset.disjoint_union_left.mp hd).2
  exact ⟨hab.1, ⟨hab.2.1, hc, hbc⟩,
    Finset.disjoint_union_right.mpr ⟨hab.2.2, hac⟩⟩

lemma placements_valid {t out r : Tree α}
    (hv : (node t out).Valid) (hr : r ∈ placements t out) : r.Valid := by
  induction t generalizing out r with
  | leaf a => simp only [placements, Finset.mem_singleton] at hr; subst r; exact hv
  | node a b ia ib =>
      simp only [placements, Finset.mem_insert, Finset.mem_union] at hr
      rcases hr with rfl | h | h
      · exact hv
      · exact ia (valid_rotation hv) h
      · have hv' : (node (node b a) out).Valid :=
          ⟨valid_node_comm hv.1, hv.2.1, by simpa [taxa, Finset.union_comm] using hv.2.2⟩
        exact ib (valid_rotation hv') h

lemma rootings_valid {g r : Tree α} (hv : g.Valid) (hr : r ∈ rootings g) : r.Valid := by
  cases g with
  | leaf a => simp only [rootings, Finset.mem_singleton] at hr; subst r; trivial
  | node l u =>
      rcases Finset.mem_union.mp hr with hl | hu
      · exact placements_valid hv hl
      · exact placements_valid (valid_node_comm hv) hu

lemma rootings_taxa {g r : Tree α} (hr : r ∈ rootings g) : r.taxa = g.taxa := by
  cases g with
  | leaf a => simp only [rootings, Finset.mem_singleton] at hr; subst r; rfl
  | node l u =>
      rcases Finset.mem_union.mp hr with hl | hu
      · exact placements_taxa hl
      · simpa only [taxa, Finset.union_comm] using placements_taxa hu

lemma graft_taxa (blocks : β → Tree α) (t : Tree β) :
    (graft blocks t).taxa = t.taxa.biUnion (fun i => (blocks i).taxa) := by
  induction t with
  | leaf i => simp [graft, taxa]
  | node l r il ir => simp [graft, taxa, il, ir, Finset.union_biUnion]

lemma graft_valid {blocks : β → Tree α}
    (separated : Pairwise (fun i j => Disjoint (blocks i).taxa (blocks j).taxa))
    (vblocks : ∀ i, (blocks i).Valid) (s : Tree β) (vs : s.Valid) :
    (graft blocks s).Valid := by
  induction s with
  | leaf i => exact vblocks i
  | node l r il ir =>
      refine ⟨il vs.1, ir vs.2.1, ?_⟩
      apply Finset.disjoint_left.mpr
      intro a ha hb
      rw [graft_taxa] at ha hb
      obtain ⟨i, hi, hai⟩ := Finset.mem_biUnion.mp ha
      obtain ⟨j, hj, haj⟩ := Finset.mem_biUnion.mp hb
      have hij : i ≠ j := by
        intro he; subst j
        exact Finset.disjoint_left.mp vs.2.2 hi hj
      exact Finset.disjoint_left.mp (separated hij) hai haj

lemma graft_taxa_congr {G S : β → Tree α} (same : ∀ i, (G i).taxa = (S i).taxa)
    (t : Tree β) : (graft G t).taxa = (graft S t).taxa := by
  induction t with
  | leaf i => exact same i
  | node l r il ir => simp only [graft, taxa, il, ir]

lemma graft_disjoint {blocks : β → Tree α} {t : Tree β} {C : Finset α}
    (h : ∀ i ∈ t.taxa, Disjoint (blocks i).taxa C) :
    Disjoint (graft blocks t).taxa C := by
  induction t with
  | leaf i => exact h i (by simp [taxa])
  | node l r il ir =>
      apply Finset.disjoint_union_left.mpr
      exact ⟨il (fun i hi => h i (Finset.mem_union_left _ hi)),
        ir (fun i hi => h i (Finset.mem_union_right _ hi))⟩

lemma graft_subset_iff (blocks : β → Tree α) (t : Tree β) (C : Finset α) :
    (graft blocks t).taxa ⊆ C ↔ ∀ i ∈ t.taxa, (blocks i).taxa ⊆ C := by
  rw [graft_taxa]
  constructor
  · intro h i hi a ha
    exact h (Finset.mem_biUnion.mpr ⟨i, hi, ha⟩)
  · intro h a ha
    obtain ⟨i, hi, hai⟩ := Finset.mem_biUnion.mp ha
    exact h i hi hai

lemma block_subset_union_iff {blocks : β → Tree α}
    (separated : Pairwise (fun i j => Disjoint (blocks i).taxa (blocks j).taxa))
    (I : Finset β) (i : β) :
    (blocks i).taxa ⊆ I.biUnion (fun j => (blocks j).taxa) ↔ i ∈ I := by
  constructor
  · intro h
    obtain ⟨a, ha⟩ := (blocks i).taxa_nonempty
    obtain ⟨j, hj, haj⟩ := Finset.mem_biUnion.mp (h ha)
    by_cases hij : i = j
    · simpa only [hij] using hj
    · exact False.elim (Finset.disjoint_left.mp (separated hij) ha haj)
  · intro hi a ha
    exact Finset.mem_biUnion.mpr ⟨i, hi, ha⟩

lemma block_disjoint_union {blocks : β → Tree α}
    (separated : Pairwise (fun i j => Disjoint (blocks i).taxa (blocks j).taxa))
    {I : Finset β} {i : β} (hi : i ∉ I) :
    Disjoint (blocks i).taxa (I.biUnion (fun j => (blocks j).taxa)) := by
  apply Finset.disjoint_left.mpr
  intro a ha hb
  obtain ⟨j, hj, haj⟩ := Finset.mem_biUnion.mp hb
  have hij : i ≠ j := fun he => hi (by simpa only [he] using hj)
  exact Finset.disjoint_left.mp (separated hij) ha haj

/-- Whole-block lineage counts are exactly the quotient lineage counts. -/
theorem lineages_graft_union {blocks : β → Tree α}
    (separated : Pairwise (fun i j => Disjoint (blocks i).taxa (blocks j).taxa))
    (I : Finset β) (t : Tree β) :
    lineages (I.biUnion (fun i => (blocks i).taxa)) (graft blocks t) = lineages I t := by
  induction t with
  | leaf i =>
      by_cases hi : i ∈ I
      · rw [graft, lineages_of_subset ((block_subset_union_iff separated I i).2 hi)]
        simp [lineages, hi]
      · rw [graft, lineages_zero_of_disjoint (block_disjoint_union separated hi)]
        simp [lineages, hi]
  | node l r il ir =>
      have test : (graft blocks l).taxa ∪ (graft blocks r).taxa ⊆
          I.biUnion (fun i => (blocks i).taxa) ↔ l.taxa ∪ r.taxa ⊆ I := by
        change (graft blocks (.node l r)).taxa ⊆ _ ↔ (Tree.node l r).taxa ⊆ I
        rw [graft_subset_iff]
        constructor
        · intro h i hi; exact (block_subset_union_iff separated I i).1 (h i hi)
        · intro h i hi; exact (block_subset_union_iff separated I i).2 (h hi)
      by_cases h : l.taxa ∪ r.taxa ⊆ I
      · simp only [graft, lineages, if_pos h, if_pos (test.mpr h)]
      · have hn : ¬(graft blocks l).taxa ∪ (graft blocks r).taxa ⊆
            I.biUnion (fun i => (blocks i).taxa) := fun he => h (test.mp he)
        simp only [graft, lineages, if_neg h, if_neg hn, il, ir]

/-- With unique macro labels, a subset of one block has the same lineage count
    inside every core rooting, regardless of the topology inside that block. -/
theorem lineages_graft_one {blocks : β → Tree α} {i : β} {C : Finset α}
    (outside : ∀ j, j ≠ i → Disjoint (blocks j).taxa C)
    (t : Tree β) (valid : t.Valid) :
    lineages C (graft blocks t) = if i ∈ t.taxa then lineages C (blocks i) else 0 := by
  induction t with
  | leaf j =>
      by_cases hji : j = i
      · subst j; simp [graft, taxa]
      · have h := lineages_zero_of_disjoint (outside j hji)
        simp [graft, taxa, hji, Ne.symm hji, h]
  | node l r il ir =>
      have hn : ¬(graft blocks l).taxa ∪ (graft blocks r).taxa ⊆ C := by
        by_cases hi : i ∈ l.taxa
        · have hri : i ∉ r.taxa := fun hr => Finset.disjoint_left.mp valid.2.2 hi hr
          have hd : Disjoint (graft blocks r).taxa C := graft_disjoint (fun j hj =>
            outside j (fun he => hri (he ▸ hj)))
          exact fun h => not_subset_of_disjoint hd (Finset.subset_union_right.trans h)
        · have hd : Disjoint (graft blocks l).taxa C := graft_disjoint (fun j hj =>
            outside j (fun he => hi (he ▸ hj)))
          exact fun h => not_subset_of_disjoint hd (Finset.subset_union_left.trans h)
      simp only [graft, lineages, if_neg hn, il valid.1, ir valid.2.1, taxa,
        Finset.mem_union]
      by_cases hl : i ∈ l.taxa <;> by_cases hr : i ∈ r.taxa
      · exact False.elim (Finset.disjoint_left.mp valid.2.2 hl hr)
      all_goals simp [hl, hr]

lemma dc_eq_of_lineages (s : Tree α) {g h : Tree α}
    (heq : ∀ C ∈ s.clades, lineages C g = lineages C h) : dc g s = dc h s := by
  apply Nat.le_antisymm
  · exact dc_mono_of_lineages s (fun C hC => (heq C hC).le)
  · exact dc_mono_of_lineages s (fun C hC => (heq C hC).ge)

lemma dc_graft_block {G S : β → Tree α}
    (separated : Pairwise (fun i j => Disjoint (G i).taxa (G j).taxa))
    (same : ∀ i, (G i).taxa = (S i).taxa)
    {g : Tree β} (vg : g.Valid) {i : β} (hi : i ∈ g.taxa) :
    dc (graft G g) (S i) = dc (G i) (S i) := by
  apply dc_eq_of_lineages
  intro C hC
  have outside : ∀ j, j ≠ i → Disjoint (G j).taxa C := by
    intro j hji
    have sub : C ⊆ (G i).taxa := by rw [same i]; exact clade_subset hC
    exact (separated hji).mono_right sub
  simpa only [hi, if_pos] using lineages_graft_one outside g vg

/-- Exact rooted cost substitution. Internal block disagreements are retained
    as a common additive term, rather than assumed absent. -/
theorem rooted_graft_cost {G S : β → Tree α}
    (separated : Pairwise (fun i j => Disjoint (G i).taxa (G j).taxa))
    (same : ∀ i, (G i).taxa = (S i).taxa)
    (g s : Tree β) (vg : g.Valid) (cover : s.taxa ⊆ g.taxa) :
    dc (graft G g) (graft S s) = dc g s + sumLeaves (fun i => dc (G i) (S i)) s := by
  induction s with
  | leaf i =>
      have hi := cover (by simp [taxa] : i ∈ (leaf i : Tree β).taxa)
      simpa only [graft, dc, sumLeaves, zero_add] using dc_graft_block separated same vg hi
  | node l r il ir =>
      have hl := il (Finset.subset_union_left.trans cover)
      have hr := ir (Finset.subset_union_right.trans cover)
      have hc : lineages ((graft S l).taxa ∪ (graft S r).taxa) (graft G g) =
          lineages (l.taxa ∪ r.taxa) g := by
        change lineages (graft S (.node l r)).taxa (graft G g) = _
        rw [← graft_taxa_congr same (.node l r), graft_taxa]
        exact lineages_graft_union separated _ g
      simp only [graft, dc, sumLeaves, hl, hr, hc]
      omega

lemma graft_clade {blocks : β → Tree α} {s : Tree β} {i : β} (hi : i ∈ s.taxa) :
    (blocks i).taxa ∈ (graft blocks s).clades := by
  induction s with
  | leaf j =>
      have hij : i = j := by simpa [taxa] using hi
      subst i; exact (blocks j).taxa_mem_clades
  | node l r il ir =>
      rcases Finset.mem_union.mp hi with hl | hr
      · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (il hl))
      · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (ir hr))

lemma graft_placements_mem (blocks : β → Tree α) {t out r : Tree β}
    (hr : r ∈ placements t out) : graft blocks r ∈ placements (graft blocks t) (graft blocks out) := by
  induction t generalizing out r with
  | leaf i =>
      simp only [placements, Finset.mem_singleton] at hr
      subst r; exact self_mem_placements _ _
  | node a b ia ib =>
      simp only [placements, Finset.mem_insert, Finset.mem_union] at hr
      rcases hr with rfl | h | h
      · exact self_mem_placements _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (ia h))
      · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (ib h))

/-- Every actual interior-block root is dominated by an actual core-edge root.
    The recursion enumerates all edges, so completeness is not an assumption. -/
theorem clamp_grafted_placements {blocks : β → Tree α} {s : Tree α}
    (vs : s.Valid) (clades : ∀ i, (blocks i).taxa ∈ s.clades)
    (t out : Tree β) (vg : (node (graft blocks t) (graft blocks out)).Valid)
    {r : Tree α} (hr : r ∈ placements (graft blocks t) (graft blocks out)) :
    ∃ q ∈ placements t out, dc (graft blocks q) s ≤ dc r s := by
  induction t generalizing out r with
  | leaf i =>
      refine ⟨node (leaf i) out, self_mem_placements _ _, ?_⟩
      exact common_clade_root_clamp vs (clades i) vg.2.2 hr
  | node a b ia ib =>
      simp only [graft, placements, Finset.mem_insert, Finset.mem_union] at hr
      rcases hr with rfl | h | h
      · exact ⟨node (node a b) out, self_mem_placements _ _, le_rfl⟩
      · obtain ⟨q, hq, hcost⟩ := ia (.node b out) (valid_rotation vg) h
        exact ⟨q, Finset.mem_insert_of_mem (Finset.mem_union_left _ hq), hcost⟩
      · have vg' : (node (node (graft blocks b) (graft blocks a)) (graft blocks out)).Valid := by
          refine ⟨valid_node_comm vg.1, vg.2.1, ?_⟩
          change Disjoint ((graft blocks b).taxa ∪ (graft blocks a).taxa) (graft blocks out).taxa
          rw [Finset.union_comm]
          exact vg.2.2
        obtain ⟨q, hq, hcost⟩ := ib (.node a out) (valid_rotation vg') h
        exact ⟨q, Finset.mem_insert_of_mem (Finset.mem_union_right _ hq), hcost⟩

lemma umdc_le {g s r : Tree α} (hr : r ∈ rootings g) : umdc g s ≤ dc r s :=
  Finset.inf'_le _ hr

lemma le_umdc {g s : Tree α} {k : ℕ} (h : ∀ r ∈ rootings g, k ≤ dc r s) :
    k ≤ umdc g s := Finset.le_inf' (rootings_nonempty g) _ h

lemma umdc_attained (g s : Tree α) : ∃ r ∈ rootings g, umdc g s = dc r s :=
  Finset.exists_mem_eq_inf' (rootings_nonempty g) _

/-- The common-pendant-clade contraction identity for the actual minimum over
    all gene rootings. Both input trees are complete, with arbitrary block shapes. -/
theorem umdc_graft [Fintype β] {G S : β → Tree α}
    (separated : Pairwise (fun i j => Disjoint (G i).taxa (G j).taxa))
    (same : ∀ i, (G i).taxa = (S i).taxa)
    (l r s : Tree β) (vg : (node l r).Valid)
    (fullg : (node l r).taxa = Finset.univ) (fulls : s.taxa = Finset.univ)
    (vgraft : (graft G (.node l r)).Valid) (vs : (graft S s).Valid) :
    umdc (graft G (.node l r)) (graft S s) =
      umdc (.node l r) s + sumLeaves (fun i => dc (G i) (S i)) s := by
  have hb : ∀ i, (G i).taxa ∈ (graft S s).clades := by
    intro i
    rw [same i]
    exact graft_clade (by rw [fulls]; exact Finset.mem_univ i)
  have cover {q : Tree β} (hq : q ∈ rootings (.node l r)) : s.taxa ⊆ q.taxa := by
    rw [rootings_taxa hq, fullg, fulls]
  apply Nat.le_antisymm
  · obtain ⟨q, hq, heq⟩ := umdc_attained (.node l r) s
    have hq' : graft G q ∈ rootings (graft G (.node l r)) := by
      rcases Finset.mem_union.mp hq with h | h
      · exact Finset.mem_union_left _ (graft_placements_mem G h)
      · exact Finset.mem_union_right _ (graft_placements_mem G h)
    have bound := umdc_le (s := graft S s) hq'
    rw [rooted_graft_cost separated same q s (rootings_valid vg hq) (cover hq)] at bound
    simpa only [heq] using bound
  · apply le_umdc
    intro q hq
    have hcore : ∃ q₀ ∈ rootings (.node l r), dc (graft G q₀) (graft S s) ≤ dc q (graft S s) := by
      rcases Finset.mem_union.mp hq with h | h
      · obtain ⟨q₀, hq₀, hc⟩ := clamp_grafted_placements vs hb l r vgraft h
        exact ⟨q₀, Finset.mem_union_left _ hq₀, hc⟩
      · obtain ⟨q₀, hq₀, hc⟩ := clamp_grafted_placements vs hb r l (valid_node_comm vgraft) h
        exact ⟨q₀, Finset.mem_union_right _ hq₀, hc⟩
    obtain ⟨q₀, hq₀, hc⟩ := hcore
    rw [rooted_graft_cost separated same q₀ s (rootings_valid vg hq₀) (cover hq₀)] at hc
    exact (Nat.add_le_add_right (umdc_le hq₀) _).trans hc

end Tree
end UMDCBias
