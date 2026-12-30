module

public import Bicomb.GrowthTree

@[expose] public noncomputable section

namespace Bicomb
open scoped Classical
variable {x c s u v : Labels} {h : Hierarchy}

namespace Growth

def pairs (h : Hierarchy) : Hierarchy := h.filter fun a => a.card = 2

theorem pair_nonempty (hu : u ∈ pairs h) : u.Nonempty :=
  Finset.card_pos.mp (by rw [(Finset.mem_filter.mp hu).2]; decide)

theorem has_pair (hb : Binary x h) (hn : 2 ≤ x.card) : ∃ u ∈ pairs h, u ⊆ x := by
  induction hb with
  | leaf i => simp at hn
  | @node x y a b ha hb hd iha ihb =>
    by_cases hx : 2 ≤ x.card
    · obtain ⟨u, hu, hs⟩ := iha hx
      obtain ⟨hu, hc⟩ := Finset.mem_filter.mp hu
      exact ⟨u, Finset.mem_filter.mpr
        ⟨Finset.mem_insert_of_mem (Finset.mem_union_left _ hu), hc⟩,
        hs.trans Finset.subset_union_left⟩
    by_cases hy : 2 ≤ y.card
    · obtain ⟨u, hu, hs⟩ := ihb hy
      obtain ⟨hu, hc⟩ := Finset.mem_filter.mp hu
      exact ⟨u, Finset.mem_filter.mpr
        ⟨Finset.mem_insert_of_mem (Finset.mem_union_right _ hu), hc⟩,
        hs.trans Finset.subset_union_right⟩
    have hc := Finset.card_union_of_disjoint hd
    exact ⟨x ∪ y, Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, by omega⟩,
      Finset.Subset.refl _⟩

theorem pair_below (hb : Binary x h) (hc : c ∈ h) (hn : 2 ≤ c.card) :
    ∃ u ∈ pairs h, u ⊆ c := by
  obtain ⟨g, hg, ht⟩ := subtree hb hc
  obtain ⟨u, hu, hs⟩ := has_pair ht hn
  obtain ⟨hu, hc⟩ := Finset.mem_filter.mp hu
  exact ⟨u, Finset.mem_filter.mpr ⟨hg hu, hc⟩, hs⟩

private theorem split_large {y : Labels} {a b : Hierarchy}
    (ha : Binary x a) (hd : Disjoint x y) (hh : fork x y a b ⊆ h) (hc : branchAt (x ∪ y) h)
    (hb : Binary y b) : 2 ≤ x.card := by
  by_contra! hs
  have hpos := Finset.card_pos.mpr (Shape.tips ha)
  obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp (by omega : x.card = 1)
  apply hc.2 i (Finset.mem_union_left _ (Finset.mem_singleton_self _))
  rw [Finset.singleton_union, Finset.erase_insert (Finset.disjoint_singleton_left.mp hd)]
  exact hh (Finset.mem_insert_of_mem (Finset.mem_union_right _ (binary_root hb)))

theorem branch_pairs (hb : Binary x h) (hc : branchAt c h) (hn : 4 ≤ c.card) :
    ∃ u ∈ pairs h, ∃ v ∈ pairs h, u ⊆ c ∧ v ⊆ c ∧ v ≠ u := by
  obtain ⟨g, hg, ht⟩ := subtree hb hc.1
  cases ht with
  | leaf i => simp at hn
  | @node u v a b ha hb hd =>
    have hu := split_large ha hd hg hc hb
    have hv := split_large (h := h) hb hd.symm (by rwa [Shape.fork_comm]) (by rwa [Finset.union_comm]) ha
    obtain ⟨p, hp, hpu⟩ := has_pair ha hu
    obtain ⟨q, hq, hqv⟩ := has_pair hb hv
    have hne := pair_nonempty hp
    obtain ⟨hp, hcp⟩ := Finset.mem_filter.mp hp
    obtain ⟨hq, hcq⟩ := Finset.mem_filter.mp hq
    refine ⟨p, Finset.mem_filter.mpr ⟨hg (Finset.mem_insert_of_mem
        (Finset.mem_union_left _ hp)), hcp⟩, q, Finset.mem_filter.mpr
        ⟨hg (Finset.mem_insert_of_mem (Finset.mem_union_right _ hq)), hcq⟩,
      hpu.trans Finset.subset_union_left, hqv.trans Finset.subset_union_right, ?_⟩
    rintro rfl
    obtain ⟨i, hi⟩ := hne
    exact Finset.disjoint_left.mp hd (hpu hi) (hqv hi)

/-- Distinct cherries in a restriction lift to disjoint clusters. Each may be charged to
any nonempty descendant chosen in its own cluster. -/
theorem charge (hb : Binary x h) (s : Labels) (allowed : Hierarchy)
    (lift : ∀ a ∈ h, (a ∩ s).card = 2 → ∃ u ∈ allowed, u.Nonempty ∧ u ⊆ a) :
    cherries (restrictTree h s) ≤ allowed.card := by
  have hl : ∀ d ∈ pairs (restrictTree h s), ∃ u ∈ allowed, u.Nonempty ∧
      ∃ a ∈ h, u ⊆ a ∧ a ∩ s = d := by
    intro d hd
    obtain ⟨hd, hc⟩ := Finset.mem_filter.mp hd
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hd).1
    obtain ⟨u, hu, hu', hsub⟩ := lift a ha hc
    exact ⟨u, hu, hu', a, ha, hsub, rfl⟩
  choose! f hf hne hm using hl
  refine Finset.card_le_card_of_injOn (s := pairs (restrictTree h s)) f (fun d hd => hf d hd) ?_
  intro d hd e he hde
  obtain ⟨a, ha, hu, hs⟩ := hm d hd
  obtain ⟨b, hb', hv, ht⟩ := hm e he
  have hcd : d.card = 2 := (Finset.mem_filter.mp hd).2
  have hce : e.card = 2 := (Finset.mem_filter.mp he).2
  rcases laminar hb ha hb' with hle | hge | hdis
  · apply Finset.eq_of_subset_of_card_le _ (by omega)
    rw [← hs, ← ht]
    exact Finset.inter_subset_inter_right hle
  · symm
    apply Finset.eq_of_subset_of_card_le _ (by omega)
    rw [← hs, ← ht]
    exact Finset.inter_subset_inter_right hge
  · obtain ⟨i, hi⟩ := hne d hd
    exact (Finset.disjoint_left.mp hdis (hu hi) (hv (hde ▸ hi))).elim

end Growth

/-- Restricting a binary cladogram cannot increase the number of cherries. -/
theorem cherries_restrict (hb : Binary x h) (_hs : s ⊆ x) :
    cherries (restrictTree h s) ≤ cherries h := by
  apply Growth.charge hb s (Growth.pairs h)
  intro a ha hc
  have hn : 2 ≤ a.card := hc ▸ Finset.card_le_card (Finset.inter_subset_left (s₂ := s))
  obtain ⟨u, hu, hsub⟩ := Growth.pair_below hb ha hn
  exact ⟨u, hu, Growth.pair_nonempty hu, hsub⟩

end Bicomb
