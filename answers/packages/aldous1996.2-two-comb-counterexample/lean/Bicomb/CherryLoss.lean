module

public import Bicomb.Tail

@[expose] public noncomputable section
namespace Bicomb

open scoped Classical
open Growth (pairs)
variable {x s u c : Labels} {h : Hierarchy}

def loss (x : Labels) (h : Hierarchy) (c : Labels) : ℝ :=
  (cherries h : ℝ) - cherries (restrictTree h (x \ c))

theorem loss_bounds (hb : Binary x h) (hc : c ∈ pairs h) : 0 ≤ loss x h c ∧ loss x h c ≤ 1 := by
  obtain ⟨hm,hc'⟩ := Finset.mem_filter.mp hc
  exact ⟨sub_nonneg.mpr (by exact_mod_cast cherries_restrict hb (Finset.sdiff_subset (t := c))),
    sub_le_iff_le_add'.mpr (by exact_mod_cast deletion_loses_at_most_one hb hm hc')⟩

/-- A cluster with a unique cherry and at least two other tips regenerates
a cherry when that pair is deleted. -/
private theorem regenerates (hb : Binary x h) (hu : u ∈ h)
    (hc : c ∈ pairs h) (hn : 2 ≤ (u ∩ (x \ c)).card)
    (honly : ∀ v ∈ pairs h, v ⊆ u → v = c) : loss x h c ≤ 0 := by
  let z := x \ c
  change 2 ≤ (u ∩ z).card at hn
  have hu' : u ∩ z ∈ restrictTree h z := Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
    ⟨u,hu,rfl⟩,Finset.card_pos.mp (by omega)⟩
  have hne : z.Nonempty := (Finset.card_pos.mp (by omega : 0 < (u ∩ z).card)).mono
    Finset.inter_subset_right
  obtain ⟨v,hv,hvu⟩ := Growth.pair_below (binary_restrict hb Finset.sdiff_subset hne) hu' hn
  have hnot : v ∉ (pairs h).erase c := by
    intro hmem
    obtain ⟨hne,hmem⟩ := Finset.mem_erase.mp hmem
    exact hne (honly _ hmem (hvu.trans Finset.inter_subset_left))
  have hkeep : insert v ((pairs h).erase c) ⊆ pairs (restrictTree h z) := by
    apply Finset.insert_subset hv
    intro d hd
    obtain ⟨hne,hd⟩ := Finset.mem_erase.mp hd
    obtain ⟨hm,h2⟩ := Finset.mem_filter.mp hd
    obtain ⟨hcm,hc2⟩ := Finset.mem_filter.mp hc
    have hdj : Disjoint d c := by
      rcases Growth.laminar hb hm hcm with e | e | e
      · exact (hne (Finset.eq_of_subset_of_card_le e (by omega))).elim
      · exact (hne (Finset.eq_of_subset_of_card_le e (by omega)).symm).elim
      exact e
    have sub : d ⊆ z := Finset.subset_sdiff.mpr ⟨Growth.below hb hm, hdj⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨d,hm,Finset.inter_eq_left.mpr sub⟩,Growth.pair_nonempty hd⟩,h2⟩
  have hle := Finset.card_le_card hkeep
  rw [Finset.card_insert_of_notMem hnot, Finset.card_erase_of_mem hc,
    Nat.sub_add_cancel (Finset.card_pos.mpr ⟨_,hc⟩)] at hle
  apply sub_nonpos.mpr
  exact_mod_cast (show cherries h ≤ cherries (restrictTree h (x \ c)) from hle)

private def credit (x s : Labels) (h : Hierarchy) (c : Labels) : ℝ :=
  2 - if Disjoint c s then loss x h c else 0

private theorem credit_bound (hb : Binary x h) (hc : c ∈ pairs h) :
    1 ≤ credit x s h c := by
  unfold credit
  split <;> linarith [(loss_bounds hb hc).2]

private def descendants (h : Hierarchy) (u : Labels) : Hierarchy :=
  (pairs h).filter (· ⊆ u)

private theorem credit_below (hb : Binary x h) (hs : s ⊆ x) (hu : u ∈ h)
    (hn : (u ∩ s).card = 2) :
    2 ≤ ∑ c ∈ descendants h u, credit x s h c := by
  obtain ⟨c,hc,hcu⟩ := Growth.pair_below hb hu
    (hn ▸ Finset.card_le_card (Finset.inter_subset_left (s₂ := s)))
  by_cases htwo : 2 ≤ (descendants h u).card
  · calc
      _ ≤ ((descendants h u).card : ℝ) := by exact_mod_cast htwo
      _ = ∑ _ ∈ descendants h u, (1 : ℝ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun _ h => credit_bound hb (Finset.mem_filter.mp h).1
  have hmem : c ∈ descendants h u := Finset.mem_filter.mpr ⟨hc,hcu⟩
  have huniq : ∀ a ∈ descendants h u, a = c :=
    fun a ha => Finset.card_le_one.mp (by omega : (descendants h u).card ≤ 1) a ha c hmem
  rw [Finset.sum_eq_single_of_mem c hmem (fun a ha hne => (hne (huniq a ha)).elim)]
  unfold credit
  split
  · next hd =>
      have hi : 2 ≤ (u ∩ (x \ c)).card := by
        rw [← hn]
        exact Finset.card_le_card (Finset.inter_subset_inter (Finset.Subset.refl _)
          (Finset.subset_sdiff.mpr ⟨hs,hd.symm⟩))
      linarith [regenerates hb hu hc hi (fun a ha hsub =>
        huniq a (Finset.mem_filter.mpr ⟨ha,hsub⟩))]
  · norm_num

/-- Cherry loss on pairs disjoint from a sample is controlled by the loss on restriction. -/
theorem lost_outside (hb : Binary x h) (hs : s ⊆ x) :
    (∑ c ∈ pairs h, if Disjoint c s then loss x h c else 0) ≤
      2 * ((cherries h : ℝ) - cherries (restrictTree h s)) := by
  let d := pairs (restrictTree h s)
  have hlift : ∀ a ∈ d, ∃ v ∈ h, v ∩ s = a := fun _ ha =>
    Finset.mem_image.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1
  choose! v hv he using hlift
  have dis : (↑d : Set Labels).PairwiseDisjoint (fun a => descendants h (v a)) := by
    intro a ha b hb' hne
    have hn := (Finset.mem_filter.mp ha).2
    have hm := (Finset.mem_filter.mp hb').2
    rcases Growth.laminar hb (hv a ha) (hv b hb') with hle | hge | hd
    · have sub : a ⊆ b := by
        rw [← he a ha, ← he b hb']
        exact Finset.inter_subset_inter_right hle
      exact (hne (Finset.eq_of_subset_of_card_le sub (by omega))).elim
    · have sub : b ⊆ a := by
        rw [← he a ha, ← he b hb']
        exact Finset.inter_subset_inter_right hge
      exact (hne (Finset.eq_of_subset_of_card_le sub (by omega)).symm).elim
    exact Finset.disjoint_left.mpr fun c hc hd' => by
      obtain ⟨i,hi⟩ := Growth.pair_nonempty (Finset.mem_filter.mp hc).1
      exact Finset.disjoint_left.mp hd ((Finset.mem_filter.mp hc).2 hi) ((Finset.mem_filter.mp hd').2 hi)
  have hbound : 2 * (d.card : ℝ) ≤ ∑ c ∈ pairs h, credit x s h c := by
    calc
      _ = ∑ _ ∈ d, (2 : ℝ) := by simp [mul_comm]
      _ ≤ ∑ a ∈ d, ∑ c ∈ descendants h (v a), credit x s h c := by
        refine Finset.sum_le_sum fun a ha => credit_below hb hs (hv a ha) ?_
        rw [he a ha]
        exact (Finset.mem_filter.mp ha).2
      _ = _ := (Finset.sum_biUnion dis).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (by
        intro c hc
        obtain ⟨_, _, hmem⟩ := Finset.mem_biUnion.mp hc
        exact (Finset.mem_filter.mp hmem).1) (fun _ hc _ => le_trans zero_le_one (credit_bound hb hc))
  simp only [credit, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hbound
  change _ ≤ 2 * (((pairs h).card : ℝ) - d.card)
  linarith

end Bicomb
