module

public import TemporalRefinement.Lanes
public import TemporalRefinement.Rows

@[expose] public section

open Finset
open scoped BigOperators Classical
noncomputable section

namespace TemporalRefinement

variable {X D C : Finset ℕ} {P Q : Profile} {m : Bool} {x y z k j : ℕ} {t u : Row}


theorem Shared.lift (h : Shared (restrict P x) y z) (hp : good P) (u : Move m P x D)
    (hy : y ∉ D) (hz : z ∉ D) : Shared P y z := by
  obtain ⟨⟨hyx,hyp⟩,⟨hzx,hzp⟩⟩ := And.intro (mem_erase.mp h.1) (mem_erase.mp h.2.1)
  refine ⟨hyp,hzp,h.2.2.1,?_⟩
  intro t ht C hC
  have aux (w : ℕ) (hw : w ∈ C) (hwx : w ≠ x) (hwd : w ∉ D) (hb : C.card ≥ 2) :
      2 ≤ (C.erase x).card := by
    by_cases hx : x ∈ C
    · obtain ⟨d,hd,hs⟩ := u.cover t ht
      have hdx := (mem_erase.mp (u.inside hd)).1
      have hne : w ≠ d := fun he => hwd (he.symm ▸ hd)
      exact one_lt_card.mpr ⟨w,mem_erase.mpr ⟨hwx,hw⟩,d,
        mem_erase.mpr ⟨hdx,(hs C hC).mp hx⟩,hne⟩
    · rwa [erase_eq_of_notMem hx]
  by_cases he : C.erase x = P.taxa.erase x
  · exact iff_of_true (mem_erase.mp (he.symm ▸ h.1 : y ∈ C.erase x)).2
      (mem_erase.mp (he.symm ▸ h.2.1 : z ∈ C.erase x)).2
  suffices hh : ∀ w ∈ C, w ≠ x → w ∉ D → 2 ≤ (C.erase x).card by
    have hiff (hc : 2 ≤ (C.erase x).card) : y ∈ C ↔ z ∈ C := by
      have hi := h.2.2.2 _ (restrict_mem.mpr ⟨_,ht,rfl⟩) _
        (prune_mem.mpr ⟨⟨C,hC,rfl⟩,hc,he⟩)
      rwa [mem_erase,mem_erase,and_iff_right hyx,and_iff_right hzx] at hi
    exact ⟨fun a => (hiff (hh y a hyx hy)).mp a,fun b => (hiff (hh z b hzx hz)).mpr b⟩
  exact fun w hw hwx hwd => aux w hw hwx hwd ((hp.2.2 t ht).1 C hC).2.1

theorem lift_marker (hp : good P) (u : Move m P x D) (ht : t ∈ P.rows)
    {A B : Finset ℕ} (h : Marked (restrict P x) (prune P.taxa x t) A)
    (hab : A ⊆ B) (hd : ∀ d ∈ D, d ∈ B ∨ sib t x d)
    (hx : x ∈ B ∨ ∃ y, Shared P x y) :
    Marked P t B := by
  intro C hc hs
  have hsib (d : ℕ) (hdi : d ∈ P.taxa) (h : sib t x d) : x ∈ C ↔ d ∈ C := by
    rcases mem_insert.mp hc with rfl | he
    · exact iff_of_true u.live hdi
    exact h C he
  by_cases hcx : x ∈ C
  · rcases hx with hxb | ⟨y,hy⟩
    · exact Or.inl ⟨x,hcx,hxb⟩
    exact Or.inr ⟨x,hcx,y,(hsib y hy.2.1 (hy.2.2.2 t ht)).mp hcx,hy⟩
  have hu : C ∈ insert (restrict P x).taxa (prune P.taxa x t) := by
    apply mem_insert.mpr
    by_cases he : C = P.taxa.erase x
    · exact Or.inl he
    have ht' := (mem_insert.mp hc).resolve_left (fun he => hcx (he.symm ▸ u.live))
    exact Or.inr (prune_mem.mpr ⟨⟨C,ht',erase_eq_of_notMem hcx⟩,hs,he⟩)
  rcases h C hu hs with ⟨a,ha,ha'⟩ | ⟨y,hy,z,hz,h'⟩
  · exact Or.inl ⟨a,ha,hab ha'⟩
  by_cases hv : ∃ a ∈ C, a ∈ B
  · exact Or.inl hv
  have hnd (a : ℕ) (ha : a ∈ C) : a ∉ D := by
    intro hd'
    rcases hd a hd' with he | he
    · exact hv ⟨_,ha,he⟩
    exact hcx ((hsib _ (mem_erase.mp (u.inside hd')).2 he).mpr ha)
  exact Or.inr ⟨y,hy,z,hz,h'.lift hp u (hnd _ hy) (hnd _ hz)⟩

theorem marker_sets (hp : good P) (h : Plays m P k) :
    ∃ A : Finset ℕ, A.card ≤ 3*k ∧ ∀ t ∈ P.rows, ∃ B ⊆ A, B.card ≤ 2*k ∧ Marked P t B := by
  induction h with
  | @done P k h =>
    refine ⟨∅,by simp,fun t ht => ⟨∅,Subset.rfl,by simp,?_⟩⟩
    intro C hc hs
    have hi : C ⊆ P.taxa := by
      rcases mem_insert.mp hc with rfl | he
      · exact Subset.rfl
      exact ((hp.2.2 t ht).1 C he).1
    have hb := card_le_card hi
    omega
  | @pick P x j k D hm tail hb ih =>
    obtain ⟨A,hA,hu⟩ := ih (hm.good hp)
    have aux (t : Row) (ht : t ∈ P.rows) := hu _ (restrict_mem.mpr ⟨t,ht,rfl⟩)
    by_cases hc : D.card = 1
    · obtain ⟨d,rfl⟩ := card_eq_one.mp hc
      have hshared : Shared P x d := by
        obtain ⟨hdx,hdp⟩ := mem_erase.mp (hm.inside (mem_singleton_self _))
        refine ⟨hm.live,hdp,hdx.symm,?_⟩
        intro t ht
        obtain ⟨y,hy,hs⟩ := hm.cover t ht
        rwa [mem_singleton.mp hy] at hs
      refine ⟨A,by omega,?_⟩
      intro t ht
      obtain ⟨B,hB,hb',h⟩ := aux t ht
      refine ⟨B,hB,by omega,lift_marker hp hm ht h Subset.rfl ?_ (Or.inr ⟨_,hshared⟩)⟩
      exact fun y hy => Or.inr ((mem_singleton.mp hy).symm ▸ hshared.2.2.2 t ht)
    · have hh := card_pos.mpr hm.donors
      refine ⟨insert x (A ∪ D),?_,?_⟩
      · have := card_union_le A D
        have := card_insert_le x (A ∪ D)
        omega
      intro t ht
      obtain ⟨d,hd,hs⟩ := hm.cover t ht
      obtain ⟨B,hB,hb',h⟩ := aux t ht
      let S := insert x (B ∪ D.erase d)
      refine ⟨S,insert_subset_insert x (union_subset_union hB (erase_subset _ _)),?_,
        lift_marker hp hm ht h ?_ ?_ (Or.inl (mem_insert_self _ _))⟩
      · unfold S
        have hc := card_erase_of_mem hd
        have := card_union_le B (D.erase d)
        have := card_insert_le x (B ∪ D.erase d)
        omega
      · exact fun a ha => mem_insert_of_mem (mem_union_left _ ha)
      intro y hy
      by_cases he : y = d
      · exact Or.inr (he.symm ▸ hs)
      exact Or.inl (mem_insert_of_mem (mem_union_right _ (mem_erase.mpr ⟨he,hy⟩)))


theorem internal_hier (hs : 2 ≤ C.card) :
    C ∈ hierarchy X t ↔ C ∈ insert X t := by
  constructor
  · intro hc
    rcases mem_insert.mp hc with rfl | he
    · exact mem_insert_self _ _
    rcases mem_union.mp he with h | h
    · exact mem_insert_of_mem h
    obtain ⟨x,_,rfl⟩ := mem_image.mp h
    simp at hs
  intro hc
  rcases mem_insert.mp hc with rfl | he
  · exact mem_insert_self _ _
  exact mem_insert_of_mem (mem_union_left _ he)

theorem inside_top (ht : RowOk X t) (hc : C ∈ insert X t) : C ⊆ X := by
  rcases mem_insert.mp hc with rfl | h
  · exact Subset.rfl
  exact (ht.1 _ h).1

theorem laminar_top (ht : RowOk X t) (hc : C ∈ insert X t) (hd : D ∈ insert X t) :
    Laminar C D := by
  rcases mem_insert.mp hc with rfl | h
  · exact Or.inr (Or.inr (inside_top ht hd))
  rcases mem_insert.mp hd with rfl | g
  · exact Or.inr (Or.inl (ht.1 C h).1)
  exact ht.2 C h D g

theorem bottom_separated (hc : C ∈ bottoms X t) (hd : D ∈ bottoms X t) : ¬ C ⊂ D := by
  intro h
  let S := (hierarchy X t).filter fun B => C ⊆ B ∧ B ⊂ D
  have hh : S.Nonempty := ⟨C,mem_filter.mpr ⟨(mem_filter.mp hc).1,Subset.rfl,h⟩⟩
  obtain ⟨E,hE,he⟩ := exists_max_image S Finset.card hh
  obtain ⟨hE',hce,hed⟩ := mem_filter.mp hE
  have hm : E ∈ children X t D := by
    refine mem_filter.mpr ⟨hE',hed,?_⟩
    rintro ⟨F,hF,hef,hfd⟩
    exact (not_le_of_gt (card_lt_card hef)) (he F (mem_filter.mpr
      ⟨hF,hce.trans hef.subset,hfd⟩))
  have hE1 := (mem_filter.mp hd).2.2 E hm
  have hE2 := (mem_filter.mp hc).2.1.trans (card_le_card hce)
  omega

theorem bottom_play (hp : good P) (hr : Reduced P) (ht : t ∈ P.rows)
    (h : Plays m P k) : (bottoms P.taxa t).card ≤ 2*k := by
  obtain ⟨_,_,hA⟩ := marker_sets hp h
  obtain ⟨B,_,hB,hm⟩ := hA t ht
  have hu (C : Finset ℕ) (hc : C ∈ bottoms P.taxa t) :
      C ∈ insert P.taxa t := (internal_hier (mem_filter.mp hc).2.1).mp (mem_filter.mp hc).1
  have hw (C : Finset ℕ) (hc : C ∈ bottoms P.taxa t) : ∃ a ∈ C, a ∈ B := by
    rcases hm C (hu C hc) (mem_filter.mp hc).2.1 with he | ⟨y,_,z,_,he⟩
    · exact he
    exact (hr _ _ he).elim
  choose! f hf hg using hw
  refine (card_le_card_of_injOn f hg ?_).trans hB
  intro C hc D hd hcd
  rcases laminar_top (hp.2.2 t ht) (hu C hc) (hu D hd) with hh | hh | hh
  · exact (disjoint_left.mp hh (hf C hc) (hcd.symm ▸ hf D hd)).elim
  · exact eq_of_subset_of_not_ssubset hh (bottom_separated hc hd)
  exact (eq_of_subset_of_not_ssubset hh (bottom_separated hd hc)).symm

end TemporalRefinement
