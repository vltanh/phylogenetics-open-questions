module
public import QuartetApprox.Relabeling
@[expose] public section
namespace QuartetApprox

def rootedAnchorData (a : Nat) (data : Profile) (tri : List Nat) : Fin 3 :=
  let quad := (a::tri).mergeSort (·≤·)
  decodeAnchor quad a (data quad)

theorem anchor_insert_query (n a : Nat) (ha : a<n) (tri : List Nat)
    (htri : tri∈choose 3 ((List.range n).erase a)) :
    let quad := (a::tri).mergeSort (·≤·)
    quad∈choose 4 (List.range n) ∧ a∈quad ∧ quad.erase a=tri := by
  have hs := (mem_choose 3 _ _).mp htri
  have hnd : tri.Nodup := (List.nodup_range.erase a).sublist hs.1
  have hna : a∉tri := fun h => List.nodup_range.not_mem_erase (hs.1.subset h)
  have hquery : (a::tri).mergeSort (·≤·)∈choose 4 (List.range n) := by
    apply sorted_query_mem n 4 _ (List.nodup_cons.mpr ⟨hna,hnd⟩)
    · simp [hs.2]
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ha
      · exact List.mem_range.mp (List.erase_subset (hs.1.subset hx))
  refine ⟨hquery,(List.mergeSort_perm _ _).mem_iff.mpr (by simp),?_⟩
  exact erase_sorted_insert a tri
    ((List.pairwise_lt_range.sublist (hs.1.trans List.erase_sublist)).imp (fun h => Nat.le_of_lt h))

theorem anchor_erase_query (n a : Nat) (quad : List Nat)
    (hquad : quad∈choose 4 (List.range n)) (ha : a∈quad) :
    quad.erase a∈choose 3 ((List.range n).erase a) ∧
      (a::quad.erase a).mergeSort (·≤·)=quad := by
  have hs := (mem_choose 4 _ _).mp hquad
  refine ⟨(mem_choose 3 _ _).mpr ⟨hs.1.erase a,?_⟩,?_⟩
  · rw [List.length_erase_of_mem ha,hs.2]
  · exact ((List.mergeSort_perm _ _).trans (List.perm_cons_erase ha).symm).eq_of_pairwise'
      (List.pairwise_mergeSort' (·≤·) _)
      ((query_sorted n 4 quad hquad).imp (fun h => Nat.le_of_lt h))

theorem anchor_errors_eq_scoreOn (n a : Nat) (ha : a<n) (data : Profile) (T : Tree Nat)
    (valid : onLabels n (.fork (.tip a) T)) :
    scoreOn 3 ((List.range n).erase a) (rootedAnchorData a data) T=
      anchorErrors n data (.fork (.tip a) T) a := by
  let E := ((choose 3 ((List.range n).erase a)).filter
    (fun tri => tag T tri != rootedAnchorData a data tri)).toFinset
  have hcard : E.card=scoreOn 3 ((List.range n).erase a) (rootedAnchorData a data) T :=
    List.toFinset_card_of_nodup ((choose_nodup 3 _ (List.nodup_range.erase a)).filter _)
  have hmem (tri : List Nat) : tri∈E ↔
      tri∈choose 3 ((List.range n).erase a) ∧ tag T tri≠rootedAnchorData a data tri := by
    simp [E]
  rw [← hcard]
  unfold anchorErrors
  apply Finset.card_bij (fun tri _ => (a::tri).mergeSort (·≤·))
  · intro tri htri
    obtain ⟨hquery,herror⟩ := (hmem tri).mp htri
    have hq := anchor_insert_query n a ha tri hquery
    apply Finset.mem_filter.mpr
    refine ⟨(mem_queryErrors 4 n data _ _).mpr ⟨hq.1,?_⟩,hq.2.1⟩
    apply (anchored_decode_error n a T data valid _ hq.1 hq.2.1).mp
    simpa only [hq.2.2,rootedAnchorData] using herror
  · intro tri₁ h₁ tri₂ h₂ heq
    have he₁ := (anchor_insert_query n a ha tri₁ ((hmem tri₁).mp h₁).1).2.2
    have he₂ := (anchor_insert_query n a ha tri₂ ((hmem tri₂).mp h₂).1).2.2
    exact he₁.symm.trans ((congrArg (List.erase · a) heq).trans he₂)
  · intro quad hquad
    obtain ⟨hq,haq⟩ := Finset.mem_filter.mp hquad
    obtain ⟨hquery,herror⟩ := (mem_queryErrors 4 n data _ quad).mp hq
    have htri := anchor_erase_query n a quad hquery haq
    refine ⟨quad.erase a,(hmem _).mpr ⟨htri.1,?_⟩,htri.2⟩
    have herr := (anchored_decode_error n a T data valid quad hquery haq).mpr herror
    simpa only [rootedAnchorData,htri.2] using herr

end QuartetApprox
