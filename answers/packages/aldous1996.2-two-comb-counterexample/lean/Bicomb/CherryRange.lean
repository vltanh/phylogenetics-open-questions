module

public import Bicomb.Supply
public import Bicomb.PairBounded
public import Bicomb.ShapeSupport
public import Bicomb.AllocationPositive

@[expose] public noncomputable section

namespace Bicomb
open scoped Classical

variable {x s t : Labels} {h : Hierarchy} {n k : ℕ}

theorem cherry_bounds (hb : Binary x h) (hn : 2 ≤ x.card) :
    1 ≤ cherries h ∧ 2 * cherries h ≤ x.card := by
  obtain ⟨u, hu, _⟩ := Growth.has_pair hb hn
  refine ⟨Finset.card_pos.mpr ⟨u,hu⟩, ?_⟩
  have hd : (↑(Growth.pairs h) : Set Labels).PairwiseDisjoint id := by
    intro a ha b hb' hne
    obtain ⟨ha,hca⟩ := Finset.mem_filter.mp ha
    obtain ⟨hb',hcb⟩ := Finset.mem_filter.mp hb'
    rcases Growth.laminar hb ha hb' with h | h | h
    · exact False.elim (hne (Finset.eq_of_subset_of_card_le h (by omega)))
    · exact False.elim (hne (Finset.eq_of_subset_of_card_le h (by omega)).symm)
    exact h
  have sub : (Growth.pairs h).biUnion id ⊆ x := by
    intro i hi
    obtain ⟨u,hu,hi⟩ := Finset.mem_biUnion.mp hi
    exact Growth.below hb (Finset.mem_filter.mp hu).1 hi
  have size := Finset.card_le_card sub
  rw [Finset.card_biUnion hd, Finset.sum_congr (s₁ := Growth.pairs h) (f := fun a => (id a).card) rfl (g := fun _ => 2)
    (fun _ ha => (Finset.mem_filter.mp ha).2), Finset.sum_const, smul_eq_mul, Nat.mul_comm] at size
  exact size

private theorem comb_upper {l : List ℕ} (hl : l.Nodup) : cherries (comb l) ≤ 1 := by
  have eq : ∀ a ∈ Growth.pairs (comb l), a = (l.take 2).toFinset := by
    intro a ha
    obtain ⟨ha, hc⟩ := Finset.mem_filter.mp ha
    rcases Finset.mem_union.mp ha with ha | ha
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ha
      simp at hc
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    have hi' := (Finset.mem_Icc.mp hi).2
    rw [List.toFinset_card_of_nodup ((List.take_sublist i l).nodup hl),
      List.length_take, min_eq_left hi'] at hc
    rw [hc]
  exact Finset.card_le_one.mpr fun a ha b hb => (eq a ha).trans (eq b hb).symm

private theorem keep_pairs {d : Hierarchy} (hd : d ⊆ Growth.pairs h)
    (hs : d.biUnion id ⊆ s) : d.card ≤ cherries (restrictTree h s) := by
  apply Finset.card_le_card
  intro a ha
  have has : a ⊆ s := fun _ h => hs (Finset.mem_biUnion.mpr ⟨a,ha,h⟩)
  have hne := Growth.pair_nonempty (hd ha)
  obtain ⟨hm,hc⟩ := Finset.mem_filter.mp (hd ha)
  exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
    ⟨Finset.mem_image.mpr ⟨a,hm,Finset.inter_eq_left.mpr has⟩,hne⟩,hc⟩

private theorem paired_sample (hb : Binary x h) (hk : k ≤ cherries h)
    (hl : 2*k ≤ n) (hn : n ≤ x.card) :
    ∃ s ⊆ x, s.card = n ∧ k ≤ cherries (restrictTree h s) := by
  obtain ⟨d, -, hd, hdk⟩ := Finset.exists_subsuperset_card_eq
    (Finset.empty_subset (Growth.pairs h)) (by simp : (∅ : Hierarchy).card ≤ k) hk
  have sub : d.biUnion id ⊆ x := by
    intro i hi
    obtain ⟨a,ha,hi⟩ := Finset.mem_biUnion.mp hi
    exact Growth.below hb (Finset.mem_filter.mp (hd ha)).1 hi
  have small : (d.biUnion id).card ≤ n := by
    refine (Finset.card_biUnion_le).trans ?_
    rw [Finset.sum_congr (s₁ := d) (f := fun a => (id a).card) rfl (g := fun _ => 2) (fun _ ha => (Finset.mem_filter.mp (hd ha)).2),
      Finset.sum_const, smul_eq_mul, hdk, Nat.mul_comm]
    exact hl
  obtain ⟨s,hs,hsx,hsn⟩ := Finset.exists_subsuperset_card_eq sub small hn
  exact ⟨s,hsx,hsn,hdk ▸ keep_pairs hd hs⟩

private theorem erase_leaf (hb : Binary s h) (i : ℕ) :
    cherries h ≤ cherries (restrictTree h (s.erase i)) + 1 := by
  let d := Growth.pairs h
  have lost : (d.filter (i ∈ ·)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb'
    obtain ⟨ha,hia⟩ := Finset.mem_filter.mp ha
    obtain ⟨hb',hib⟩ := Finset.mem_filter.mp hb'
    obtain ⟨ha,hca⟩ := Finset.mem_filter.mp ha
    obtain ⟨hb',hcb⟩ := Finset.mem_filter.mp hb'
    rcases Growth.laminar hb ha hb' with h | h | h
    · exact Finset.eq_of_subset_of_card_le h (by omega)
    · exact (Finset.eq_of_subset_of_card_le h (by omega)).symm
    exact False.elim (Finset.disjoint_left.mp h hia hib)
  have keep : (d.filter (i ∉ ·)).card ≤ cherries (restrictTree h (s.erase i)) := by
    apply keep_pairs (Finset.filter_subset _ _)
    intro j hj
    obtain ⟨a,ha,hj⟩ := Finset.mem_biUnion.mp hj
    obtain ⟨ha,hia⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_erase.mpr ⟨fun e => hia (e ▸ hj), Growth.below hb (Finset.mem_filter.mp ha).1 hj⟩
  have e := Finset.card_filter_add_card_filter_not (s := d) (fun a => i ∈ a)
  change d.card ≤ _
  omega

/-- On samples of a fixed size, cherry counts have the intermediate value property. -/
theorem cherry_intermediate (hb : Binary x h) (hs : s ⊆ x) (ht : t ⊆ x)
    (hn : 2 ≤ s.card) (he : s.card = t.card)
    (hl : cherries (restrictTree h s) ≤ k) (hu : k ≤ cherries (restrictTree h t)) :
    ∃ y ⊆ x, y.card = s.card ∧ cherries (restrictTree h y) = k := by
  let good := (x.powersetCard s.card).filter (fun y => k ≤ cherries (restrictTree h y))
  have hg : good.Nonempty := ⟨t,Finset.mem_filter.mpr
    ⟨Finset.mem_powersetCard.mpr ⟨ht,he.symm⟩,hu⟩⟩
  obtain ⟨y,hy,hm⟩ := Finset.exists_min_image good (fun z => (s \ z).card) hg
  obtain ⟨hmem,hyc⟩ := Finset.mem_filter.mp hy
  obtain ⟨hyx,hye⟩ := Finset.mem_powersetCard.mp hmem
  refine ⟨y,hyx,hye,le_antisymm ?_ hyc⟩
  by_contra! hgt
  have hys : ¬ y ⊆ s := fun hsub => by
    have eq := Finset.eq_of_subset_of_card_le hsub hye.ge
    subst y
    omega
  have hsy : ¬ s ⊆ y := fun hsub =>
    hys (Finset.eq_of_subset_of_card_le hsub hye.le).symm.subset
  obtain ⟨i,hiy,his⟩ := Finset.not_subset.mp hys
  obtain ⟨j,hjs,hjy⟩ := Finset.not_subset.mp hsy
  have hsub := (Finset.erase_subset i y).trans hyx
  have hne : (y.erase i).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hiy]; omega)
  let z := insert j (y.erase i)
  have hzx : z ⊆ x := Finset.insert_subset (hs hjs) hsub
  have hz : z.card = s.card := by
    rw [show z = insert j (y.erase i) from rfl,
      Finset.card_insert_of_notMem (fun h => hjy (Finset.mem_of_mem_erase h)),
      Finset.card_erase_of_mem hiy]
    omega
  have hle := erase_leaf (binary_restrict hb hyx (hne.mono (Finset.erase_subset _ _))) i
  rw [nested_restriction h (Finset.erase_subset _ _)] at hle
  have hz' : y.erase i ⊆ z := Finset.subset_insert _ _
  have hge := cherries_restrict (binary_restrict hb hzx (hne.mono hz')) hz'
  rw [nested_restriction h hz'] at hge
  have hzm := hm z (Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hzx,hz⟩,by omega⟩)
  have hproper : s \ z ⊂ s \ y := by
    constructor
    · intro a ha
      obtain ⟨has,haz⟩ := Finset.mem_sdiff.mp ha
      exact Finset.mem_sdiff.mpr ⟨has,fun hay =>
        haz (hz' (Finset.mem_erase.mpr ⟨fun e => his (e ▸ has),hay⟩))⟩
    · exact fun hsub => (Finset.mem_sdiff.mp (hsub
        (Finset.mem_sdiff.mpr ⟨hjs,hjy⟩))).2 (Finset.mem_insert_self _ _)
  exact (Finset.card_lt_card hproper).not_ge hzm

theorem unbounded_cherry_range {p : Law} (hp : ProbabilityLaw p) (he : Exchangeable p)
    (hs : SamplingConsistent p) (hu : ¬ BoundedMean p)
    (x : Labels) (hx : 2 ≤ x.card) (k : ℕ) :
    (∃ h, 0 < p x h ∧ cherries h = k) ↔ 1 ≤ k ∧ 2*k ≤ x.card := by
  have hne : x.Nonempty := Finset.card_pos.mp (by omega)
  constructor
  · rintro ⟨h,hh,rfl⟩
    exact cherry_bounds (by_contra fun hn => hh.ne' ((hp x hne).2.1 h hn)) hx
  rintro ⟨hk,hk'⟩
  unfold BoundedMean at hu
  push Not at hu
  let m := 2^(x.card-1) + x.card
  obtain ⟨z,hzne,hmean⟩ := hu m
  obtain ⟨h,hh,hb,hsize⟩ := above_mean_bound hp hzne (fun h => (cherries h : ℝ)) m hmean
  have hbig : m < cherries h := by exact_mod_cast hsize
  have hpos : 0 < (Growth.pairs h).card := (Nat.zero_le _).trans_lt hbig
  obtain ⟨a,ha⟩ := Finset.card_pos.mp hpos
  have hlow : 2 ≤ z.card := (Finset.mem_filter.mp ha).2 ▸
    Finset.card_le_card (Growth.below hb (Finset.mem_filter.mp ha).1)
  have hbound := (cherry_bounds hb hlow).2
  have hpow := (Nat.le_add_right (2^(x.card-1)) x.card).trans hbig.le
  have hlen := (Nat.le_add_left x.card (2^(x.card-1))).trans hbig.le
  obtain ⟨l, hl, heq, hsub, hcomb⟩ := binary_large_comb (x.card-1) hb (by omega)
  have hlx := (List.toFinset_card_of_nodup hl).trans (show l.length = x.card by omega)
  obtain ⟨t,ht,htx,htk⟩ := paired_sample hb (k := k) (by omega) hk' (by omega)
  obtain ⟨y,hy,hyc,hyk⟩ := cherry_intermediate hb hsub ht (by omega) (hlx.trans htx.symm)
    (by rw [hcomb]; exact (comb_upper hl).trans hk) htk
  have hyne : y.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨u,hu,eq⟩ := supply_transfer he hyne (hyc.trans hlx) _
    (hh.trans_le (mass_le_restriction hp hs hyne hy h))
  exact ⟨u,hu,eq.symm.trans hyk⟩

theorem cherry_range {p : Law} (hp : ProbabilityLaw p) (he : Exchangeable p)
    (hs : SamplingConsistent p) (hg : PairElimination p) (hgir : 0 < p fiveLabels giraffe)
    (x : Labels) (hx : 2 ≤ x.card) (k : ℕ) :
    (∃ h, 0 < p x h ∧ cherries h = k) ↔ 1 ≤ k ∧ 2*k ≤ x.card := by
  apply unbounded_cherry_range hp he hs _ x hx k
  exact fun h => hgir.ne' ((support_iff_giraffe_zero hp he hs).mp
    ((pair_bounded_iff hp he hs hg).mp h))

end Bicomb
