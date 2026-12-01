module
public import QuartetApprox.QuartetDistance
@[expose] public section
namespace QuartetApprox

def queryErrors (arity n : Nat) (data : Profile) (t : Tree Nat) : Finset (List Nat) :=
  ((choose arity (List.range n)).filter (fun q => tag t q != data q)).toFinset

@[simp] theorem mem_queryErrors (arity n : Nat) (data : Profile) (t : Tree Nat) (q : List Nat) :
    q∈queryErrors arity n data t ↔ q∈choose arity (List.range n) ∧ tag t q≠data q := by
  simp [queryErrors]

@[simp] theorem queryErrors_card (arity n : Nat) (data : Profile) (t : Tree Nat) :
    (queryErrors arity n data t).card=score arity n data t :=
  List.toFinset_card_of_nodup ((choose_nodup arity _ List.nodup_range).filter _)

theorem score_triangle (arity n : Nat) (data : Profile) (t u : Tree Nat) :
    score arity n data t≤ score arity n data u+score arity n (tag u) t := by
  have hsub : queryErrors arity n data t⊆queryErrors arity n data u∪queryErrors arity n (tag u) t := by
    intro q hq
    obtain ⟨hquery,herr⟩ := (mem_queryErrors arity n data t q).mp hq
    by_cases hu : tag u q=data q
    · exact Finset.mem_union_right _ ((mem_queryErrors arity n (tag u) t q).mpr ⟨hquery,by simpa [hu] using herr⟩)
    · exact Finset.mem_union_left _ ((mem_queryErrors arity n data u q).mpr ⟨hquery,hu⟩)
  have h := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  simpa only [queryErrors_card] using h

theorem distance_triangle (arity n : Nat) (data : Profile) (t u : Tree Nat) :
    score arity n (tag u) t≤ score arity n data t+score arity n data u := by
  have hsub : queryErrors arity n (tag u) t⊆queryErrors arity n data t∪queryErrors arity n data u := by
    intro q hq
    obtain ⟨hquery,herr⟩ := (mem_queryErrors arity n (tag u) t q).mp hq
    by_cases ht : tag t q=data q
    · exact Finset.mem_union_right _ ((mem_queryErrors arity n data u q).mpr ⟨hquery,by simpa [ht,ne_comm] using herr⟩)
    · exact Finset.mem_union_left _ ((mem_queryErrors arity n data t q).mpr ⟨hquery,ht⟩)
  have h := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  simpa only [queryErrors_card] using h

theorem lifted_score_bound (n : Nat) (data : Profile) (t u : Tree Nat)
    (ht : onLabels n t) (hu : onLabels n u) :
    score 4 n data t≤ score 4 n data u+(n-3)*(score 3 n data t+score 3 n data u) := by
  calc
    _ ≤ score 4 n data u+score 4 n (tag u) t := score_triangle 4 n data t u
    _ ≤ score 4 n data u+(n-3)*score 3 n (tag u) t :=
      Nat.add_le_add_left (quartet_rooted_distance n t u ht hu) _
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left _ (distance_triangle 3 n data t u)) _

def anchorErrors (n : Nat) (data : Profile) (t : Tree Nat) (a : Nat) : Nat :=
  ((queryErrors 4 n data t).filter (fun q => a∈q)).card

/-- Each actual erroneous quartet is incident to exactly four anchor choices. -/
theorem anchor_error_incidence (n : Nat) (data : Profile) (t : Tree Nat) :
    (∑ a∈Finset.range n, anchorErrors n data t a)=4*score 4 n data t := by
  unfold anchorErrors
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  have hper : ∀ q∈queryErrors 4 n data t,
      (∑ a∈Finset.range n, if a∈q then 1 else 0)=4 := by
    intro q hq
    have hs := (mem_choose 4 _ _).mp ((mem_queryErrors 4 n data t q).mp hq).1
    have hnd : q.Nodup := List.nodup_range.sublist hs.1
    have hsub : q.toFinset⊆Finset.range n := by
      intro x hx
      exact Finset.mem_range.mpr (List.mem_range.mp (hs.1.subset (List.mem_toFinset.mp hx)))
    have hfilter : (Finset.range n).filter (fun a => a∈q)=q.toFinset := by
      ext a
      simp only [Finset.mem_filter,List.mem_toFinset]
      exact and_iff_right_of_imp (fun h => hsub (List.mem_toFinset.mpr h))
    rw [← Finset.card_filter,hfilter,List.toFinset_card_of_nodup hnd,hs.2]
  calc
    _ = ∑ _q∈queryErrors 4 n data t, 4 := Finset.sum_congr rfl hper
    _ = _ := by simp; ring

theorem low_error_anchor (n : Nat) (positive : 0<n) (data : Profile) (t : Tree Nat) :
    ∃ a∈Finset.range n, n*anchorErrors n data t a≤4*score 4 n data t := by
  have h := low_anchor (Finset.range n) ⟨0,by simpa using positive⟩
    (anchorErrors n data t) (score 4 n data t) (anchor_error_incidence n data t)
  simpa only [Finset.card_range] using h

end QuartetApprox
