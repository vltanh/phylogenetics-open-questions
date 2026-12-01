module
public import QuartetApprox.AnchorQueries
@[expose] public section
namespace QuartetApprox

theorem pieces_length_bound (t : Tree Nat) (unique : (labels t).Nodup)
    (f : Nat → Fragment) (S : Finset Nat)
    (supported : ∀ x∈labels t, f x≠.empty → x∈S) : (pieces f t).length≤S.card := by
  let select := fun x : Nat => decide (f x≠.empty)
  have hisSome : ∀ x : Nat, (if f x=.empty then (none : Option Fragment) else some (f x)).isSome=select x := by
    intro x
    by_cases hx : f x=.empty <;> simp [hx,select]
  have hlen : (pieces f t).length=((labels t).filter select).length := by
    simp only [pieces_labels,List.length_filterMap_eq_countP,hisSome,List.countP_eq_length_filter]
  rw [hlen,← List.toFinset_card_of_nodup (unique.filter select)]
  apply Finset.card_le_card
  intro x hx
  have hm := List.mem_filter.mp (List.mem_toFinset.mp hx)
  exact supported x hm.1 (by simpa [select] using hm.2)

theorem anchored_triplet_fixed (n a : Nat) (T U : Tree Nat)
    (hT : onLabels n (.fork (.tip a) T)) (hU : onLabels n (.fork (.tip a) U))
    (tri : List Nat) (htri : tri∈choose 3 (List.range n)) (ha : a∈tri) :
    tag (.fork (.tip a) T) tri=tag (.fork (.tip a) U) tri := by
  have hs := (mem_choose 3 _ _).mp htri
  have proper : tri.Nodup := List.nodup_range.sublist hs.1
  obtain ⟨b,c,d,rfl⟩ := List.length_eq_three.mp hs.2
  let f := queryColor (Request.mk b c d 0)
  have hndT := List.nodup_cons.mp (nodup_onLabels n (.fork (.tip a) T) hT)
  have same : (labels T).Perm (labels U) := (hT.trans hU.symm).cons_inv
  let S := [b,c,d].toFinset.erase a
  have hcard : S.card=2 := by
    rw [Finset.card_erase_of_mem (List.mem_toFinset.mpr ha),List.toFinset_card_of_nodup proper]
    rfl
  have few : (pieces f T).length≤2 := by
    rw [← hcard]
    apply pieces_length_bound T hndT.2 f S
    intro x hx hne
    apply Finset.mem_erase.mpr
    exact ⟨(fun h => hndT.1 (h ▸ hx)),by simpa using (queryColor_nonempty_iff (Request.mk b c d 0) x).mp hne⟩
  apply rootTag_congr_summaries
  change combine (f a) (summarize f T)=combine (f a) (summarize f U)
  rw [local_summary_invariant T U f same few]

theorem tag_without_anchor (a : Nat) (T : Tree Nat) (tri : List Nat)
    (length : tri.length=3) (fresh : a∉tri) : tag (.fork (.tip a) T) tri=tag T tri := by
  obtain ⟨b,c,d,rfl⟩ := List.length_eq_three.mp length
  apply rootTag_congr_summaries
  have hcolor : queryColor (Request.mk b c d 0) a=.empty := by
    by_contra hne
    exact fresh (by simpa using (queryColor_nonempty_iff (Request.mk b c d 0) a).mp hne)
  simp only [summarize,hcolor,combine_empty_left]

/-- Rooted differences between trees sharing the anchor root are precisely
the differences on the remaining three-leaf queries. -/
theorem anchored_rooted_distance (n a : Nat) (T U : Tree Nat)
    (hT : onLabels n (.fork (.tip a) T)) (hU : onLabels n (.fork (.tip a) U)) :
    score 3 n (tag (.fork (.tip a) U)) (.fork (.tip a) T)=
      scoreOn 3 ((List.range n).erase a) (tag U) T := by
  let E := ((choose 3 ((List.range n).erase a)).filter (fun tri => tag T tri != tag U tri)).toFinset
  have hcard : E.card=scoreOn 3 ((List.range n).erase a) (tag U) T :=
    List.toFinset_card_of_nodup ((choose_nodup 3 _ (List.nodup_range.erase a)).filter _)
  have hmem (tri : List Nat) : tri∈E ↔
      tri∈choose 3 ((List.range n).erase a) ∧ tag T tri≠tag U tri := by simp [E]
  have hset : queryErrors 3 n (tag (.fork (.tip a) U)) (.fork (.tip a) T)=E := by
    ext tri
    rw [mem_queryErrors,hmem]
    constructor
    · rintro ⟨hquery,herror⟩
      have hs := (mem_choose 3 _ _).mp hquery
      have hna : a∉tri := fun h => herror (anchored_triplet_fixed n a T U hT hU tri hquery h)
      have hsub : tri.Sublist ((List.range n).erase a) := by
        simpa only [List.erase_eq_self_iff.mpr hna] using hs.1.erase a
      refine ⟨(mem_choose 3 _ _).mpr ⟨hsub,hs.2⟩,?_⟩
      simpa only [tag_without_anchor a T tri hs.2 hna,tag_without_anchor a U tri hs.2 hna] using herror
    · rintro ⟨hquery,herror⟩
      have hs := (mem_choose 3 _ _).mp hquery
      have hna : a∉tri := fun h => List.nodup_range.not_mem_erase (hs.1.subset h)
      refine ⟨(mem_choose 3 _ _).mpr ⟨hs.1.trans List.erase_sublist,hs.2⟩,?_⟩
      simpa only [tag_without_anchor a T tri hs.2 hna,tag_without_anchor a U tri hs.2 hna] using herror
  rw [← queryErrors_card,hset,hcard]

end QuartetApprox
