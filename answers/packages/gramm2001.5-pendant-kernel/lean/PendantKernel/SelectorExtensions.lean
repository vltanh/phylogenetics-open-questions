module
public import PendantKernel.SelectorTrees
@[expose] public section
noncomputable section
namespace PendantKernel

def selectorExtensions (V : Finset Nat) (f : Nat → Nat) (R q : Finset Nat) : Finset (Finset Nat) :=
  (transversals V f R).filter (fun W => q ⊆ W)

def remainingTaxa (V : Finset Nat) (f : Nat → Nat) (q : Finset Nat) : Finset Nat :=
  V.filter (fun x => f x ∉ q.image f)

theorem selector_extensions_card (V R q : Finset Nat) (f : Nat → Nat)
    (qsub : q ⊆ V) (qinj : Set.InjOn f q) (qmaps : q.image f ⊆ R) :
    (selectorExtensions V f R q).card =
      ∏ r ∈ R\q.image f, (V.filter (fun x => f x = r)).card := by
  classical
  let A := transversals (remainingTaxa V f q) f (R\q.image f)
  have bij : A.card = (selectorExtensions V f R q).card := by
    apply Finset.card_bij (fun Z _ => q ∪ Z)
    · intro Z hZ
      obtain ⟨Zsub,Zim,Zinj⟩ := (mem_transversals (remainingTaxa V f q) f (R\q.image f) Z).mp hZ
      apply Finset.mem_filter.mpr
      refine ⟨?_,Finset.subset_union_left⟩
      apply (mem_transversals V f R (q ∪ Z)).mpr
      refine ⟨?_,?_,?_⟩
      · exact Finset.union_subset qsub (Zsub.trans (Finset.filter_subset _ _))
      · rw [Finset.image_union,Zim,Finset.union_sdiff_of_subset qmaps]
      · intro a ha b hb heq
        rcases Finset.mem_union.mp ha with ha | ha <;> rcases Finset.mem_union.mp hb with hb | hb
        · exact qinj ha hb heq
        · have nf := (Finset.mem_filter.mp (Zsub hb)).2
          exact (nf (heq ▸ Finset.mem_image_of_mem f ha)).elim
        · have nf := (Finset.mem_filter.mp (Zsub ha)).2
          exact (nf (heq.symm ▸ Finset.mem_image_of_mem f hb)).elim
        · exact Zinj ha hb heq
    · intro Z hZ Y hY heq
      have Zsub := ((mem_transversals (remainingTaxa V f q) f (R\q.image f) Z).mp hZ).1
      have Ysub := ((mem_transversals (remainingTaxa V f q) f (R\q.image f) Y).mp hY).1
      apply Finset.Subset.antisymm
      · intro x hx
        have hm : x ∈ q ∪ Y := by rw [← heq]; exact Finset.mem_union_right _ hx
        rcases Finset.mem_union.mp hm with hq | hY
        · exact ((Finset.mem_filter.mp (Zsub hx)).2 (Finset.mem_image_of_mem f hq)).elim
        · exact hY
      · intro x hx
        have hm : x ∈ q ∪ Z := by rw [heq]; exact Finset.mem_union_right _ hx
        rcases Finset.mem_union.mp hm with hq | hZ
        · exact ((Finset.mem_filter.mp (Ysub hx)).2 (Finset.mem_image_of_mem f hq)).elim
        · exact hZ
    · intro W hW
      obtain ⟨hW,qW⟩ := Finset.mem_filter.mp hW
      obtain ⟨Wsub,Wim,Winj⟩ := (mem_transversals V f R W).mp hW
      let Z := W\q
      refine ⟨Z,?_,Finset.union_sdiff_of_subset qW⟩
      apply (mem_transversals (remainingTaxa V f q) f (R\q.image f) Z).mpr
      refine ⟨?_,?_,?_⟩
      · intro x hx
        obtain ⟨hxW,hxq⟩ := Finset.mem_sdiff.mp hx
        apply Finset.mem_filter.mpr
        refine ⟨Wsub hxW,?_⟩
        intro hf
        obtain ⟨y,hy,hyx⟩ := Finset.mem_image.mp hf
        have yx : y = x := Winj (qW hy) hxW hyx
        exact hxq (yx ▸ hy)
      · rw [image_diff_in W W q f Winj Finset.Subset.rfl qW,Wim]
      · intro x hx y hy hxy
        exact Winj (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hy).1 hxy
  rw [← bij,transversals_card]
  apply Finset.prod_congr rfl
  intro r hr
  have nr := (Finset.mem_sdiff.mp hr).2
  congr 1
  ext x
  simp only [remainingTaxa,Finset.mem_filter]
  constructor
  · intro h; exact ⟨h.1.1,h.2⟩
  · intro h
    exact ⟨⟨h.1,by simpa only [h.2] using nr⟩,h.2⟩

theorem selector_extensions_weight (V R q : Finset Nat) (f : Nat → Nat)
    (qsub : q ⊆ V) (qinj : Set.InjOn f q) (qmaps : q.image f ⊆ R) :
    (selectorExtensions V f R q).card * fibreWeight V f (q.image f) =
      (transversals V f R).card := by
  classical
  rw [selector_extensions_card V R q f qsub qinj qmaps,transversals_card]
  unfold fibreWeight
  have dis : Disjoint (R\q.image f) (q.image f) := by
    apply Finset.disjoint_left.mpr
    intro r hr hin
    exact (Finset.mem_sdiff.mp hr).2 hin
  rw [← Finset.prod_union dis,Finset.sdiff_union_of_subset qmaps]

theorem selector_extensions_empty (V R q : Finset Nat) (f : Nat → Nat)
    (notinj : ¬Set.InjOn f q) : selectorExtensions V f R q = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro W hW
  obtain ⟨hW,qW⟩ := Finset.mem_filter.mp hW
  have Winj := ((mem_transversals V f R W).mp hW).2.2
  exact notinj (fun x hx y hy hxy => Winj (qW hx) (qW hy) hxy)

end PendantKernel
