module

public import LoanCriteria.BudgetDefs
public import LoanCriteria.GridLower

@[expose] public section

namespace LoanCriteria

open scoped Classical

theorem choices_exact {V S : Type*} [Fintype V] [Fintype S] (G : Genetic V)
    (h : ℕ) (tip : V → S) (a : Row (Sym2 V)) :
    a ∈ choices G h tip ↔ ∃ q c, Extension G h tip c ∧ ConvexHistory G q c ∧
      (∀ x, q x ≠ G.parent x → c (q x) = c x) ∧ optionRow G q c = a := by
  simp only [choices,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and,Prod.exists]
  exact ⟨fun ⟨q,c,⟨ec,hq,hc⟩,e⟩ => ⟨q,c,ec,hq,hc,e⟩,
    fun ⟨q,c,ec,hq,hc,e⟩ => ⟨q,c,⟨ec,hq,hc⟩,e⟩⟩

theorem compatible_iff {V S : Type*} [Fintype V] [Fintype S] (G : Genetic V)
    (h : ℕ) (tip : V → S) :
    (∅,0) ∈ choices G h tip ↔ ∃ c, Extension G h tip c ∧ ConvexHistory G G.parent c := by
  rw [choices_exact]
  constructor
  · rintro ⟨q,c,ec,hq,hc,he⟩
    have ht : transmissions G q c = ∅ :=
      Finset.card_eq_zero.mp (congrArg Prod.snd he)
    have eq : q = G.parent := by
      ext x
      by_contra ne
      have hx := mem_transmissions.mpr ⟨ne,hc x ne⟩
      rw [ht] at hx
      exact Finset.notMem_empty x hx
    exact ⟨c,ec,eq ▸ hq⟩
  · rintro ⟨c,ec,hq⟩
    refine ⟨G.parent,c,ec,hq,fun _ ne => (ne rfl).elim,?_⟩
    simp [optionRow,transmissions]

theorem prune_covers {E : Type*} (A : Finset (Row E)) (y : Row E) (hy : y ∈ A) :
    ∃ x ∈ prune A, Uses x y := by
  let D := A.filter fun x => Uses x y
  have yd : y ∈ D := Finset.mem_filter.mpr ⟨hy,Finset.Subset.refl _,le_rfl⟩
  obtain ⟨x,xd,best⟩ := D.exists_min_image (fun z => z.1.card + z.2) ⟨y,yd⟩
  obtain ⟨xa,xy⟩ := Finset.mem_filter.mp xd
  refine ⟨x,Finset.mem_filter.mpr ⟨xa,?_⟩,xy⟩
  intro w wa wx
  have wd : w ∈ D := Finset.mem_filter.mpr ⟨wa,wx.1.trans xy.1,wx.2.trans xy.2⟩
  have tot := best w wd
  have sub := Finset.card_le_card wx.1
  have le := wx.2
  exact Prod.ext (Finset.eq_of_subset_of_card_le wx.1 (by omega)) (by omega)

private lemma cross_mem {E : Type*} (A B : Finset (Row E)) (y : Row E) :
    y ∈ cross A B ↔ ∃ u ∈ A, ∃ v ∈ B, fuse u v = y := by
  simp only [cross,Finset.mem_biUnion,Finset.mem_image]

theorem search_correct {E : Type*} (r : List (Finset (Row E))) :
    search r ⊆ products r ∧ ∀ y ∈ products r, ∃ x ∈ search r, Uses x y := by
  induction r with
  | nil =>
    simp only [search,products]
    exact ⟨Finset.Subset.refl _,fun y hy => ⟨y,hy,Finset.Subset.refl _,le_rfl⟩⟩
  | cons A r ih =>
    rw [search,products]
    constructor
    · intro y hy
      obtain ⟨u,hu,v,hv,rfl⟩ := (cross_mem _ _ _).mp (Finset.mem_filter.mp hy).1
      exact (cross_mem _ _ _).mpr ⟨u,hu,v,ih.1 hv,rfl⟩
    · intro y hy
      obtain ⟨u,hu,v,hv,rfl⟩ := (cross_mem _ _ _).mp hy
      obtain ⟨w,hw,wv⟩ := ih.2 v hv
      obtain ⟨x,hx,xw⟩ := prune_covers (cross A (search r)) (fuse u w)
        ((cross_mem _ _ _).mpr ⟨u,hu,w,hw,rfl⟩)
      exact ⟨x,hx,xw.1.trans (Finset.union_subset_union (Finset.Subset.refl _) wv.1),
        xw.2.trans (Nat.add_le_add_left wv.2 _)⟩

theorem contact_bound {E : Type*} (r : List (Finset (Row E)))
    (cost : ∀ A ∈ r, ∀ a ∈ A, a.1.card ≤ a.2) (y : Row E) (hy : y ∈ products r) :
    y.1.card ≤ y.2 := by
  induction r generalizing y with
  | nil =>
    simp only [products,Finset.mem_singleton] at hy
    simp [hy]
  | cons A r ih =>
    rw [products,cross_mem] at hy
    obtain ⟨u,hu,v,hv,rfl⟩ := hy
    exact (Finset.card_union_le u.1 v.1).trans
      (Nat.add_le_add (cost A (by simp) u hu)
        (ih (fun B hb => cost B (by simp [hb])) v hv))

theorem fits_iff {E : Type*} (K : Finset (List (Finset (Row E)))) (b p l : ℕ) :
    Fits K b p l ↔ Within (scores K) b p l := by
  simp only [Within,scores,Finset.mem_biUnion,Finset.mem_image]
  constructor
  · rintro ⟨T,ht,y,hy,hi,hp,hl⟩
    obtain ⟨x,hx,hxy⟩ := (search_correct T).2 y hy
    exact ⟨_,⟨T,ht,x,hx,rfl⟩,hi,(Finset.card_le_card hxy.1).trans hp,hxy.2.trans hl⟩
  · rintro ⟨_,⟨T,ht,x,hx,rfl⟩,hi,hp,hl⟩
    exact ⟨T,ht,x,(search_correct T).1 hx,hi,hp,hl⟩

end LoanCriteria
