module

public import TemporalRefinement.Binary
public import TemporalRefinement.Fans

@[expose] public section

open Finset
open scoped BigOperators Classical
noncomputable section

namespace TemporalRefinement

variable {X D C : Finset ℕ} {P Q : Profile} {m : Bool} {x y z k j : ℕ} {t u : Row}


def extent (t : Row) (C : Finset ℕ) (x : ℕ) : Finset ℕ :=
  insert x ((t.filter fun B => x ∈ B ∧ ¬ C ⊆ B).biUnion id)

theorem seeded : x ∈ extent t C x := mem_insert_self _ _

theorem fan_intersects (hf : Fan t C) (hx : x ∈ C) (hy : y ∈ C)
    (hy' : y ∈ extent t C x) : y = x := by
  rcases mem_insert.mp hy' with he | he
  · exact he
  obtain ⟨B,hB,hby⟩ := mem_biUnion.mp he
  obtain ⟨hb,hbx,hne⟩ := mem_filter.mp hB
  by_contra hn
  exact hne (hf B hb y hy hby x hx hbx hn)

theorem extent_subset (ht : RowOk X t) (hx : x ∈ X) :
    extent t C x ⊆ X := by
  intro y hy
  rcases mem_insert.mp hy with he | he
  · exact he.symm ▸ hx
  obtain ⟨B,hB,hy⟩ := mem_biUnion.mp he
  exact (ht.1 _ (mem_filter.mp hB).1).1 hy

theorem extent_le (ht : RowOk X t) (hx : x ∈ C) (hd : D ∈ t) (hcd : C ⊆ D) :
    extent t C x ⊆ D := by
  intro y hy
  rcases mem_insert.mp hy with he | he
  · exact he.symm ▸ hcd hx
  obtain ⟨B,hB,hy⟩ := mem_biUnion.mp he
  obtain ⟨hb,hbx,hh⟩ := mem_filter.mp hB
  rcases ht.2 B hb D hd with he | he | he
  · exact (disjoint_left.mp he hbx (hcd hx)).elim
  · exact he hy
  exact (hh (hcd.trans he)).elim

theorem extent_hit (ht : RowOk X t) (hd : D ∈ t) (hn : ¬ C ⊆ D)
    (he : ¬Disjoint (extent t C x) D) : D ⊆ extent t C x := by
  obtain ⟨y,hy,hy'⟩ := not_disjoint_iff.mp he
  have aux (hdx : x ∈ D) : D ⊆ extent t C x :=
    fun _ ha => mem_insert_of_mem (mem_biUnion.mpr ⟨D,mem_filter.mpr ⟨hd,hdx,hn⟩,ha⟩)
  rcases mem_insert.mp hy with he | he
  · exact aux (he ▸ hy')
  obtain ⟨B,hB,hby⟩ := mem_biUnion.mp he
  obtain ⟨hb,hbx,_⟩ := mem_filter.mp hB
  rcases ht.2 B hb D hd with he | he | he
  · exact (disjoint_left.mp he hby hy').elim
  · exact aux (he hbx)
  exact fun _ ha => mem_insert_of_mem (mem_biUnion.mpr ⟨_,hB,he ha⟩)

theorem fan_extension (ht : RowOk X t) (hf : Fan t C) (hi : C ⊆ X)
    (hx : x ∈ C) (hy : y ∈ C.erase x) (hc : 3 ≤ C.card) :
    RowOk X (insert (extent t C x ∪ extent t C y) t) := by
  obtain ⟨hyx,hy'⟩ := mem_erase.mp hy
  let E := extent t C x ∪ extent t C y
  have hh (D : Finset ℕ) (hd : D ∈ t) : Laminar E D := by
    by_cases he : C ⊆ D
    · exact Or.inr (Or.inl (union_subset (extent_le ht hx hd he) (extent_le ht hy' hd he)))
    by_cases ha : Disjoint (extent t C x) D
    · by_cases hb : Disjoint (extent t C y) D
      · exact Or.inl (disjoint_union_left.mpr ⟨ha,hb⟩)
      exact Or.inr (Or.inr ((extent_hit ht hd he hb).trans subset_union_right))
    exact Or.inr (Or.inr ((extent_hit ht hd he ha).trans subset_union_left))
  constructor
  · intro B hB
    rcases mem_insert.mp hB with he | he
    · rw [he]
      refine ⟨union_subset (extent_subset ht (hi hx)) (extent_subset ht (hi hy')),
        one_lt_card.mpr ⟨x,mem_union_left _ seeded,y,mem_union_right _ seeded,hyx.symm⟩,?_⟩
      intro hX
      have hsub : C ⊆ {x,y} := by
        intro z hz
        have hz' := hi hz
        rw [← hX] at hz'
        rcases mem_union.mp hz' with hu | hu
        · exact mem_insert.mpr (Or.inl (fan_intersects hf hx hz hu))
        exact mem_insert_of_mem (mem_singleton.mpr (fan_intersects hf hy' hz hu))
      have := card_le_card hsub
      rw [card_eq_two.mpr ⟨_,_,hyx.symm,rfl⟩] at this
      omega
    exact ht.1 _ he
  intro B hB D hD
  rcases mem_insert.mp hB with hb | hb <;> rcases mem_insert.mp hD with hd | hd
  · rw [hb,hd]
    exact Or.inr (Or.inl Subset.rfl)
  · exact hb.symm ▸ hh D hd
  · rw [hd]
    rcases hh B hb with he | he | he
    · exact Or.inl he.symm
    · exact Or.inr (Or.inr he)
    exact Or.inr (Or.inl he)
  exact ht.2 _ hb _ hd

theorem fan_bound (ht : RowOk X t) (hf : Fan t C) (hi : C ⊆ X) :
    C.card ≤ max 2 ((resolutions X t).card + 1) := by
  by_cases hs : C.card ≤ 2
  · exact hs.trans (le_max_left _ _)
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < C.card by omega)
  have ne : X.Nonempty := ⟨_,hi hx⟩
  let E (y : ℕ) := extent t C x ∪ extent t C y
  have ex (y : ℕ) (hy : y ∈ C.erase x) : ∃ u ∈ resolutions X t, E y ∈ u := by
    have ok := fan_extension ht hf hi hx hy (by omega)
    have hp : good ⟨X,{insert (E y) t}⟩ := by
      refine ⟨ne,singleton_nonempty _,?_⟩
      intro r hr
      rw [show r = _ from mem_singleton.mp hr]
      exact ok
    obtain ⟨G,hg,_,hall⟩ := picks_to_network hp (one_row_plays ok ne true)
    obtain ⟨A,ha,hsub⟩ := hall _ (mem_singleton_self _)
    obtain ⟨he,htu⟩ := insert_subset_iff.mp hsub
    exact ⟨_,switching_resolution hg ha htu,he⟩
  choose! f hmem hsub using ex
  have hain {i j : ℕ} (hi : i ∈ C.erase x) (hj : j ∈ C.erase x)
      (he : E i ⊆ E j) : i = j := by
    obtain ⟨hne,hii⟩ := mem_erase.mp hi
    rcases mem_union.mp (he (mem_union_right _ (seeded (x := i)))) with hu | hu
    · exact (hne (fan_intersects hf hx hii hu)).elim
    exact fan_intersects hf (mem_erase.mp hj).2 hii hu
  have hle : (C.erase x).card ≤ (resolutions X t).card := by
    apply card_le_card_of_injOn f hmem
    intro i hi j hj he
    have hj' : E j ∈ f i := he.symm ▸ hsub j hj
    rcases (mem_filter.mp (hmem i hi)).2.2.2.2 _ (hsub i hi) _ hj' with hd | hd | hd
    · exact (disjoint_left.mp hd (mem_union_left _ seeded) (mem_union_left _ seeded)).elim
    · exact hain hi hj hd
    exact (hain hj hi hd).symm
  rw [card_erase_of_mem hx] at hle
  omega

theorem width_resolutions (P : Profile) (hp : good P) :
    Width {P with rows := maximalRows P} (max 2 (resolutionBound P + 1)) := by
  intro t ht A hi hf
  have hb : (resolutions P.taxa t).card ≤ resolutionBound P :=
    le_sup (f := fun v => (resolutions P.taxa v).card) ht
  exact (fan_bound (hp.2.2 t (mem_filter.mp ht).1) hf hi).trans (by omega)

theorem maximal_exists (ht : t ∈ P.rows) : ∃ u ∈ maximalRows P, t ⊆ u := by
  let S := P.rows.filter fun u => t ⊆ u
  obtain ⟨u,hu,hmax⟩ := exists_max_image S Finset.card
    ⟨t,mem_filter.mpr ⟨ht,Subset.rfl⟩⟩
  obtain ⟨hu',htu⟩ := mem_filter.mp hu
  refine ⟨u,mem_filter.mpr ⟨hu',?_⟩,htu⟩
  rintro ⟨v,hv,huv⟩
  exact (not_le_of_gt (card_lt_card huv)) (hmax v
    (mem_filter.mpr ⟨hv,htu.trans huv.subset⟩))

theorem maximal_good (hp : good P) : good {P with rows := maximalRows P} := by
  obtain ⟨t,ht⟩ := hp.2.1
  obtain ⟨u,hu,_⟩ := maximal_exists ht
  exact ⟨hp.1,⟨u,hu⟩,fun t ht => hp.2.2 t (mem_filter.mp ht).1⟩

theorem maximal_safe : Feasible m {P with rows := maximalRows P} k ↔ Feasible m P k := by
  constructor
  · rintro ⟨G,hg,hk,hd⟩
    refine ⟨G,hg,hk,?_⟩
    intro t ht
    obtain ⟨u,hu,htu⟩ := maximal_exists ht
    obtain ⟨A,ha,hua⟩ := hd _ hu
    exact ⟨_,ha,htu.trans hua⟩
  rintro ⟨G,hg,hk,hd⟩
  exact ⟨G,hg,hk,fun t ht => hd t (mem_filter.mp ht).1⟩

theorem width_binary (hp : good P) (hb : allBinary P) : Width P 2 := by
  intro t ht A hi hf
  have hs : (resolutions P.taxa t).card ≤ 1 := by
    suffices resolutions P.taxa t ⊆ {t} by simpa only [card_singleton] using card_le_card this
    intro u hu
    obtain ⟨htu,hsize,_⟩ := (mem_filter.mp hu).2
    exact mem_singleton.mpr (eq_of_subset_of_card_le htu (by rw [hsize,hb t ht])).symm
  exact (fan_bound (hp.2.2 _ ht) hf hi).trans (by omega)

end TemporalRefinement
