module

public import TemporalRefinement.Clusters

@[expose] public section

open Finset
open scoped BigOperators Classical
noncomputable section

namespace TemporalRefinement

variable {X D C : Finset ℕ} {P Q : Profile} {m : Bool} {x y z k j : ℕ} {t u : Row}

variable {G H : Graph} {p q : ℕ → V} {s v w r : V} {A B : Finset Arc}


theorem Fringe.refined (h : Fringe m G H X q p x D r) (c : Together G H p r y A B)
    (hy : y ∈ D) (hn : 3 ≤ X.card) :
    (trees H B (X.erase x) p).card + 1 ≤ (trees G A X q).card := by
  let S := trees H B (X.erase x) p
  have hyx := mem_erase.mp (h.inside hy)
  have hi : insert {y} S ⊆ (trees G A X q).image (fun C => C.erase x) := by
    intro C hc
    have leaf : y ∈ beneath B (X.erase x) p (p y) :=
      mem_filter.mpr ⟨h.inside hy, Relation.ReflTransGen.refl⟩
    have aux : ∃ v ∈ H.vertices, beneath B (X.erase x) p v = C := by
      rcases mem_insert.mp hc with he | he
      · refine ⟨_,h.port hy,?_⟩
        rw [he]
        exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr leaf)
          (by rw [card_singleton];exact tiny (h.origin y hy) c.2.1.1 h.tag)).symm
      exact mem_image.mp (mem_filter.mp he).1
    obtain ⟨v,hv,hv'⟩ := aux
    have eq : (beneath A X q v).erase x = C := (h.old_labels c hv).trans hv'
    refine mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_image_of_mem _ (h.old_sub hv),?_,?_⟩,eq⟩
    · rcases mem_insert.mp hc with he | he
      · have hy' : y ∈ (beneath A X q v).erase x := by rw [eq,he];exact mem_singleton_self _
        have hy'' := (mem_erase.mp hy').2
        exact one_lt_card.mpr ⟨_,(h.twin c hy hv).mpr hy'',_,hy'',hyx.1.symm⟩
      have hs : 2 ≤ C.card := (mem_filter.mp he).2.1
      rw [← eq] at hs
      exact hs.trans (card_le_card (erase_subset _ _))
    intro heq
    rw [heq] at eq
    rcases mem_insert.mp hc with he | he
    · have hsz := card_erase_of_mem h.live
      rw [eq,he,card_singleton] at hsz
      omega
    exact (mem_filter.mp he).2.2 eq.symm
  have hne : ({y} : Finset ℕ) ∉ S := by
    intro hh
    have he : 2 ≤ ({y} : Finset ℕ).card := (mem_filter.mp hh).2.1
    simp at he
  have hle := (card_le_card hi).trans card_image_le
  rw [card_insert_of_notMem hne] at hle
  exact hle

theorem switching_binary (hg : Fits m G X q) (ha : switching G A) :
    (trees G A X q).card = X.card - 2 := by
  induction hn : X.card using Nat.strong_induction_on generalizing G q X A with
  | ind n ih =>
    have hle := row_bound (trees_ok (X := X) (p := q) hg.toBase ha)
    by_cases hs : X.card ≤ 2
    · omega
    obtain ⟨x,r,h⟩ := hg.latest_event (by omega)
    obtain ⟨H,p,D,hf⟩ := h.peel hg
    obtain ⟨y,hy,B,c⟩ := hf.select ha
    have hlt : (X.erase x).card < n := by rw [card_erase_of_mem h.label];omega
    have hsmall := ih _ hlt (hf.shrink hg) c.2.1 rfl
    have hge := hf.refined c hy (by omega)
    rw [hsmall,card_erase_of_mem h.label] at hge
    omega

theorem switching_resolution (hg : valid m G X) (ha : switching G A)
    (h : t ⊆ clades G A X) : clades G A X ∈ resolutions X t := by
  have hc : RowOk X (clades G A X) := trees_ok (from_valid hg).toBase ha
  refine mem_filter.mpr ⟨mem_powerset.mpr ?_,h,switching_binary (from_valid hg) ha,
    fun D hd => (hc.1 _ hd).2,hc.2⟩
  exact fun _ hd => mem_powerset.mpr (hc.1 _ hd).1

theorem certificate {m : Bool} {P : Profile} {k R : ℕ} (hp : good P) (hr : resolutionBound P ≤ R)
    (h : ¬ Feasible m P k) :
    ∃ S ⊆ P.rows, S.Nonempty ∧ S.card ≤ (Finset.range (2^k+1)).sum (fun i => R^i) ∧
      ¬ Feasible m { P with rows := S } k := by
  let Q := {P with rows := maximalRows P}
  have hbad : ¬Feasible m Q k := by
    rintro ⟨G,hg,hk,hd⟩
    refine h ⟨G,hg,hk,?_⟩
    intro t ht
    let S := P.rows.filter fun u => t ⊆ u
    obtain ⟨u,hu,hmax⟩ := exists_max_image S Finset.card
      ⟨t,mem_filter.mpr ⟨ht,Subset.rfl⟩⟩
    obtain ⟨hu',htu⟩ := mem_filter.mp hu
    have hm : u ∈ Q.rows := by
      refine mem_filter.mpr ⟨hu',?_⟩
      rintro ⟨v,hv,huv⟩
      exact (not_le_of_gt (card_lt_card huv)) (hmax v
        (mem_filter.mpr ⟨hv,htu.trans huv.subset⟩))
    obtain ⟨A,ha,hua⟩ := hd _ hm
    exact ⟨_,ha,htu.trans hua⟩
  have empty : ∃ G, valid m G Q.taxa ∧ rank G ≤ k := by
    have ok : good ⟨P.taxa,{∅}⟩ := by simp [good,hp.1]
    obtain ⟨G,hg,hk,_⟩ := picks_to_network ok
      (one_row_plays (by simp [RowOk]) hp.1 m)
    exact ⟨G,hg,hk.trans (Nat.zero_le k)⟩
  have bound (t : Row) (ht : t ∈ Q.rows) : (resolutions Q.taxa t).card ≤ R :=
    (le_sup (f := fun u => (resolutions P.taxa u).card) ht).trans hr
  have hrec (G : Graph) (hg : valid m G Q.taxa) (_ : rank G ≤ k) (t : Row) (_ : t ∈ Q.rows)
      (ht : Displays G Q.taxa t) : ∃ u ∈ resolutions Q.taxa t, switchingRows G Q.taxa u := by
    obtain ⟨A,ha,ht⟩ := ht
    exact ⟨_,switching_resolution hg ha ht,mem_image_of_mem _
      (show A ∈ allSwitchings G from mem_filter.mpr ⟨mem_powerset.mpr ha.1,ha⟩)⟩
  obtain ⟨S,hs,he,hsize,hno⟩ := profile_certificate_from_lists Q k R (resolutions Q.taxa)
    bound (fun _ _ _ hu => (mem_filter.mp hu).2.1) hrec empty hbad
  rw [search_nodes_eq_sum] at hsize
  exact ⟨S,hs.trans (filter_subset _ _),he,hsize,hno⟩

end TemporalRefinement
