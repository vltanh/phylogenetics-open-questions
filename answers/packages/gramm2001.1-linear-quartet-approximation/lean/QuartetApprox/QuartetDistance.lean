module
public import QuartetApprox.QuartetRestriction
public import QuartetApprox.Bounds
@[expose] public section
namespace QuartetApprox

def containingQuartets (n : Nat) (tri : List Nat) : Finset (List Nat) :=
  (choose 4 (List.range n)).toFinset.filter (fun quad => tri.Sublist quad)

theorem containingQuartets_card (n : Nat) (tri : List Nat)
    (htri : tri∈choose 3 (List.range n)) : (containingQuartets n tri).card≤n-3 := by
  have hs := (mem_choose 3 _ _).mp htri
  have htnd : tri.Nodup := List.nodup_range.sublist hs.1
  have htcard : tri.toFinset.card=3 := by rw [List.toFinset_card_of_nodup htnd,hs.2]
  have htrange : tri.toFinset⊆Finset.range n := by
    intro x hx
    exact Finset.mem_range.mpr (List.mem_range.mp (hs.1.subset (List.mem_toFinset.mp hx)))
  have hcover : containingQuartets n tri⊆
      (Finset.range n \ tri.toFinset).image (fun x => (x::tri).mergeSort (·≤·)) := by
    intro quad hquad
    obtain ⟨hquad,hsub⟩ := Finset.mem_filter.mp hquad
    have hq := (mem_choose 4 _ _).mp (List.mem_toFinset.mp hquad)
    have hqnd := List.nodup_range.sublist hq.1
    have hqcard : quad.toFinset.card=4 := by rw [List.toFinset_card_of_nodup hqnd,hq.2]
    have hsubsets : tri.toFinset⊆quad.toFinset := by
      intro x hx
      exact List.mem_toFinset.mpr (hsub.subset (List.mem_toFinset.mp hx))
    have hdiffcard : (quad.toFinset \ tri.toFinset).card=1 := by
      rw [Finset.card_sdiff_of_subset hsubsets,hqcard,htcard]
    obtain ⟨x,hx⟩ := Finset.card_eq_one.mp hdiffcard
    have hxin : x∈quad.toFinset \ tri.toFinset := by rw [hx]; simp
    have hxnot : x∉tri := by simpa using (Finset.mem_sdiff.mp hxin).2
    have hxrange : x∈Finset.range n := by
      exact Finset.mem_range.mpr (List.mem_range.mp
        (hq.1.subset (List.mem_toFinset.mp (Finset.mem_sdiff.mp hxin).1)))
    have hset : quad.toFinset={x}∪tri.toFinset := by
      rw [← hx,Finset.sdiff_union_of_subset hsubsets]
    have hperm : quad.Perm (x::tri) := by
      apply (List.perm_ext_iff_of_nodup hqnd (List.nodup_cons.mpr ⟨hxnot,htnd⟩)).mpr
      intro y
      have hm : y∈quad.toFinset ↔ y∈({x}∪tri.toFinset : Finset Nat) := by rw [hset]
      simpa using hm
    have heq : (x::tri).mergeSort (·≤·)=quad := by
      exact ((List.mergeSort_perm _ _).trans hperm.symm).eq_of_pairwise'
        (List.pairwise_mergeSort' (·≤·) _)
        ((query_sorted n 4 quad (List.mem_toFinset.mp hquad)).imp (fun h => Nat.le_of_lt h))
    exact Finset.mem_image.mpr ⟨x,Finset.mem_sdiff.mpr ⟨hxrange,by simpa using hxnot⟩,heq⟩
  calc
    _ ≤ ((Finset.range n \ tri.toFinset).image (fun x => (x::tri).mergeSort (·≤·))).card :=
      Finset.card_le_card hcover
    _ ≤ (Finset.range n \ tri.toFinset).card := Finset.card_image_le
    _ = n-3 := by rw [Finset.card_sdiff_of_subset htrange,Finset.card_range,htcard]

/-- The source's distance comparison for the actual rooted and unrooted tags. -/
theorem quartet_rooted_distance (n : Nat) (t u : Tree Nat)
    (ht : onLabels n t) (hu : onLabels n u) :
    score 4 n (tag u) t≤(n-3)*score 3 n (tag u) t := by
  let errors := ((choose 4 (List.range n)).filter (fun quad => tag t quad != tag u quad)).toFinset
  have hcard : errors.card=score 4 n (tag u) t :=
    List.toFinset_card_of_nodup ((choose_nodup 4 _ List.nodup_range).filter _)
  have hcover : errors⊆(erroneousTriples n (tag u) t).biUnion (containingQuartets n) := by
    intro quad hquad
    have hq : quad∈choose 4 (List.range n) ∧ tag t quad≠tag u quad := by simpa [errors] using hquad
    obtain ⟨tri,htri,hdifferent⟩ := quartet_query_witness n t u ht hu quad hq.1 hq.2
    have hs := (mem_choose 3 quad tri).mp htri
    have hquery : tri∈choose 3 (List.range n) :=
      (mem_choose 3 _ _).mpr ⟨hs.1.trans ((mem_choose 4 _ _).mp hq.1).1,hs.2⟩
    refine Finset.mem_biUnion.mpr ⟨tri,(mem_erroneousTriples n (tag u) t tri).mpr ⟨hquery,hdifferent⟩,?_⟩
    exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hq.1,hs.1⟩
  have hbound := cover_bound errors (erroneousTriples n (tag u) t) (containingQuartets n) (n-3)
    hcover (fun tri htri => containingQuartets_card n tri ((mem_erroneousTriples n (tag u) t tri).mp htri).1)
  simpa only [hcard,erroneousTriples_card,Nat.mul_comm] using hbound

end QuartetApprox
