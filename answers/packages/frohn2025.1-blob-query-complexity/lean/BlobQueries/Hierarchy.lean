module

public import BlobQueries.HierarchyDefs
public import BlobQueries.Consensus

@[expose] public section

noncomputable section

namespace BlobQueries.Consensus

open Finset

variable {α H : Type} [DecidableEq α]

variable {F : H → Tree α} {Y A B i j k : Finset α} {P : Finset (Finset α)} {r x : α}

@[simp] theorem mem_pivots : A ∈ pivots r (consensus F Y) ↔
    Cut F Y A ∧ r ∉ A ∧ 2 ≤ A.card := by simp [pivots]

@[simp] theorem mem_children : i ∈ children (consensus F Y) A ↔
    Cut F Y i ∧ i ⊂ A ∧ ∀ j, Cut F Y j → i ⊆ j → j ⊂ A → j = i := by
  simp [children]

theorem child_cover (ha : A ∈ pivots r (consensus F Y)) (hx : x ∈ A) :
    ∃ i ∈ children (consensus F Y) A, x ∈ i := by
  obtain ⟨ca, _, ha₂⟩ := mem_pivots.mp ha
  let D := (consensus F Y).filter fun i => x ∈ i ∧ i ⊂ A
  have hi : {x} ⊂ A := by
    refine ⟨singleton_subset_iff.mpr hx, fun h => ?_⟩
    have hc := card_le_card h
    rw [card_singleton] at hc
    omega
  have hxD : {x} ∈ D := mem_filter.mpr ⟨mem_consensus.mpr
    (cut_leaf F (ca.sub hx) (ha₂.trans (card_le_card ca.sub))), mem_singleton_self _, hi⟩
  obtain ⟨i, hid, hmax⟩ := exists_max_image D card ⟨_, hxD⟩
  obtain ⟨ci, hxi, hia⟩ := mem_filter.mp hid
  refine ⟨i, mem_children.mpr ⟨mem_consensus.mp ci, hia, ?_⟩, hxi⟩
  intro j cj hij hja
  exact (eq_of_subset_of_card_le hij (hmax j (mem_filter.mpr
    ⟨mem_consensus.mpr cj, hij hxi, hja⟩))).symm

theorem children_many (ha : A ∈ pivots r (consensus F Y)) :
    2 ≤ (children (consensus F Y) A).card := by
  obtain ⟨x, hx⟩ := (mem_pivots.mp ha).1.pos
  obtain ⟨i, hi, _⟩ := child_cover ha hx
  have his := (mem_children.mp hi).2.1
  obtain ⟨y, hy, hny⟩ := (ssubset_iff_of_subset his.1).mp his
  obtain ⟨j, hj, hyj⟩ := child_cover ha hy
  exact one_lt_card.mpr ⟨i, hi, j, hj, fun e => hny (e.symm ▸ hyj)⟩

theorem outside_children (ha : A ∈ pivots r (consensus F Y)) (hr : r ∈ Y) :
    Y \ A ∉ children (consensus F Y) A := by
  have hnr := (mem_pivots.mp ha).2.1
  exact fun h => hnr ((mem_children.mp h).2.1.1 (mem_sdiff.mpr ⟨hr, hnr⟩))

theorem branches_card (ha : A ∈ pivots r (consensus F Y)) (hr : r ∈ Y) :
    (branches Y (consensus F Y) A).card = (children (consensus F Y) A).card + 1 :=
  card_insert_of_notMem (outside_children ha hr)

/-- `lem:hierarchy` The maximal child clusters and the parent side partition the old leaves. -/
theorem branches_fan [Nonempty H] (hr : r ∈ Y) (ha : A ∈ pivots r (consensus F Y)) :
    Fan F Y (branches Y (consensus F Y) A) where
  size := by rw [branches_card ha hr]; exact Nat.add_le_add_right (children_many ha) 1
  cut hi := by
    rcases mem_insert.mp hi with rfl | hi
    · exact (mem_pivots.mp ha).1.opposite
    · exact (mem_children.mp hi).1
  cover {z} hz := by
    by_cases hza : z ∈ A
    · obtain ⟨i, hi, hzi⟩ := child_cover ha hza
      exact ⟨i, mem_insert_of_mem hi, hzi⟩
    exact ⟨Y \ A, mem_insert_self _ _, mem_sdiff.mpr ⟨hz, hza⟩⟩
  unique {i j} hi hj {z} hzi hzj := by
    rcases mem_insert.mp hi with rfl | hi <;> rcases mem_insert.mp hj with rfl | hj
    · rfl
    · exact ((mem_sdiff.mp hzi).2 ((mem_children.mp hj).2.1.1 hzj)).elim
    · exact ((mem_sdiff.mp hzj).2 ((mem_children.mp hi).2.1.1 hzi)).elim
    obtain ⟨ci, ia, mi⟩ := mem_children.mp hi
    obtain ⟨cj, ja, mj⟩ := mem_children.mp hj
    have hn := (mem_pivots.mp ha).2.1
    rcases ci.nested cj hzi hzj hr (fun h => hn (ia.1 h)) (fun h => hn (ja.1 h)) with h | h
    · exact (mi _ cj h ja).symm
    · exact mj _ ci h ia

/-- `lem:hierarchy` Every side with at least two leaves faces a branch of an internal vertex. -/
theorem cut_as_branch (hr : r ∈ Y) (hc : Cut F Y B) (hb : 2 ≤ B.card) :
    ∃ A ∈ pivots r (consensus F Y), Y \ B ∈ branches Y (consensus F Y) A := by
  by_cases hrb : r ∈ B
  · let i := Y \ B
    let D := (consensus F Y).filter fun A => i ⊂ A ∧ r ∉ A
    have ci := hc.opposite
    have hk := hb.trans (card_le_card hc.sub)
    have p := (cut_leaf F hr hk).opposite
    have hsub : i ⊂ Y \ {r} := by
      have hs : i ⊆ Y \ {r} := by
        intro z hz
        obtain ⟨hzY, hzb⟩ := mem_sdiff.mp hz
        exact mem_sdiff.mpr ⟨hzY, fun e => hzb ((mem_singleton.mp e).symm ▸ hrb)⟩
      obtain ⟨s, hsb, hsr⟩ := exists_mem_ne hb r
      exact (ssubset_iff_of_subset hs).mpr ⟨s,
        mem_sdiff.mpr ⟨hc.sub hsb, by simpa using hsr⟩, fun h => (mem_sdiff.mp h).2 hsb⟩
    obtain ⟨A, ha, hmin⟩ := exists_min_image D card ⟨_, mem_filter.mpr
      ⟨mem_consensus.mpr p, hsub, by simp⟩⟩
    obtain ⟨ca, hia, hn⟩ := mem_filter.mp ha
    have hi : 0 < i.card := card_pos.mpr ci.pos
    have ha₂ : 2 ≤ A.card := by have := card_lt_card hia; omega
    refine ⟨A, mem_pivots.mpr ⟨mem_consensus.mp ca, hn, ha₂⟩,
      mem_insert_of_mem (mem_children.mpr ⟨ci, hia, ?_⟩)⟩
    intro j cj hij hja
    by_contra hne
    have hj : i ⊂ j := ⟨hij, fun h => hne (Subset.antisymm h hij)⟩
    exact (Nat.not_le_of_lt (card_lt_card hja)) (hmin j
      (mem_filter.mpr ⟨mem_consensus.mpr cj, hj, fun h => hn (hja.1 h)⟩))
  exact ⟨B, mem_pivots.mpr ⟨hc, hrb, hb⟩, mem_insert_self _ _⟩

theorem children_disjoint [Nonempty H] (F : H → Tree α) (hr : r ∈ Y) :
    (↑(pivots r (consensus F Y)) : Set (Finset α)).PairwiseDisjoint
      (children (consensus F Y)) := by
  intro A ha B hb hab
  refine disjoint_left.mpr ?_
  intro i hi hj
  obtain ⟨ci, ia, mi⟩ := mem_children.mp hi
  obtain ⟨_, ib, mj⟩ := mem_children.mp hj
  obtain ⟨ca, hra, _⟩ := mem_pivots.mp ha
  obtain ⟨cb, hrb, _⟩ := mem_pivots.mp hb
  obtain ⟨x, hx⟩ := ci.pos
  rcases ca.nested cb (ia.1 hx) (ib.1 hx) hr hra hrb with sub | sub
  · have e := mj A ca ia.1 ⟨sub, fun ba => hab (Subset.antisymm sub ba)⟩
    exact ia.2 e.subset
  · have e := mi B cb ib.1 ⟨sub, fun ab => hab (Subset.antisymm ab sub)⟩
    exact ib.2 e.subset

theorem count_children [Nonempty H] (F : H → Tree α) (hr : r ∈ Y) (hk : 2 ≤ Y.card) :
    (∑ A ∈ pivots r (consensus F Y), (children (consensus F Y) A).card) + 1 ≤
      (pivots r (consensus F Y)).card + (Y.card - 1) := by
  let D := consensus F Y
  let V := pivots r D
  let U := V.biUnion (children D)
  let L := (Y \ {r}).image (fun z => ({z} : Finset α))
  have hs {i} (hi : Cut F Y i) (hn : r ∉ i) : i ∈ V ∪ L := by
    by_cases hcard : 2 ≤ i.card
    · exact mem_union_left _ (mem_pivots.mpr ⟨hi, hn, hcard⟩)
    have hp := card_pos.mpr hi.pos
    obtain ⟨z, rfl⟩ := card_eq_one.mp (show i.card = 1 by omega)
    have hz := hi.sub (mem_singleton_self z)
    exact mem_union_right _ (mem_image.mpr ⟨z,
      mem_sdiff.mpr ⟨hz, fun e => hn (by simp [(mem_singleton.mp e)])⟩, rfl⟩)
  have hsub : insert (Y \ {r}) U ⊆ V ∪ L := by
    intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · exact hs (cut_leaf F hr hk).opposite (by simp)
    obtain ⟨A, ha, hi⟩ := mem_biUnion.mp hi
    obtain ⟨ci, ia, _⟩ := mem_children.mp hi
    exact hs ci fun h => (mem_pivots.mp ha).2.1 (ia.1 h)
  have htop : Y \ {r} ∉ U := by
    intro h
    obtain ⟨A, ha, hi⟩ := mem_biUnion.mp h
    obtain ⟨ca, hn, _⟩ := mem_pivots.mp ha
    refine (mem_children.mp hi).2.1.2 ?_
    intro z hz
    exact mem_sdiff.mpr ⟨ca.sub hz, fun e => hn ((mem_singleton.mp e) ▸ hz)⟩
  have hbound := (card_le_card hsub).trans ((card_union_le V L).trans
    (Nat.add_le_add_left (show L.card ≤ (Y \ {r}).card from card_image_le) V.card))
  rw [card_insert_of_notMem htop, card_sdiff_of_subset (singleton_subset_iff.mpr hr),
    card_singleton] at hbound
  rw [← card_biUnion (children_disjoint F hr)]
  exact hbound

/-- `lem:hierarchy` The total excess degree is bounded by the leaf count minus two. -/
theorem degree_budget [Nonempty H] (F : H → Tree α) (hr : r ∈ Y) (hk : 2 ≤ Y.card) :
    ∑ A ∈ pivots r (consensus F Y), ((branches Y (consensus F Y) A).card - 2) ≤
      Y.card - 2 := by
  have heq : ∑ A ∈ pivots r (consensus F Y), (children (consensus F Y) A).card =
      (∑ A ∈ pivots r (consensus F Y), ((branches Y (consensus F Y) A).card - 2)) +
        (pivots r (consensus F Y)).card := by
    have ho : (pivots r (consensus F Y)).card = ∑ _ ∈ pivots r (consensus F Y), 1 := by simp
    conv_rhs => rhs; rw [ho]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun A hA => ?_
    rw [branches_card hA hr]
    have := children_many hA
    omega
  have hc := count_children F hr hk
  omega

end BlobQueries.Consensus
