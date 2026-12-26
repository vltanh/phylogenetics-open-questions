module
public import QuartetApprox.QuartetPatterns
@[expose] public section
namespace QuartetApprox

theorem rootTag_prune (A : Finset Nat) (t u : Tree Nat)
    (hp : prune (fun x => decide (x∈A)) t=some u) (a b c : Nat)
    (ha : a∈A) (hb : b∈A) (hc : c∈A) : rootTag u a b c=rootTag t a b c := by
  apply rootTag_congr_summaries
  apply prune_summary _ _ t u _ hp
  intro x hx hkeep
  have hnA : x∉A := by simpa using hkeep
  by_contra hne
  have hmem := (queryColor_nonempty_iff (Request.mk a b c 0) x).mp hne
  simp only [Finset.mem_insert,Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl
  · exact hnA ha
  · exact hnA hb
  · exact hnA hc

theorem quartetTag_congr_queries (t u : Tree Nat) (a b c d : Nat)
    (h : ∀ x∈[a,b,c,d], ∀ y∈[a,b,c,d], ∀ z∈[a,b,c,d], rootTag t x y z=rootTag u x y z) :
    quartetTag t a b c d=quartetTag u a b c d := by
  simp only [quartetTag]
  simp only [h a (by simp) b (by simp) c (by simp),h a (by simp) b (by simp) d (by simp),
    h c (by simp) d (by simp) a (by simp),h c (by simp) d (by simp) b (by simp),
    h a (by simp) c (by simp) b (by simp),h a (by simp) c (by simp) d (by simp),
    h b (by simp) d (by simp) a (by simp),h b (by simp) d (by simp) c (by simp)]

theorem quartetTag_prune (A : Finset Nat) (t u : Tree Nat)
    (hp : prune (fun x => decide (x∈A)) t=some u) (a b c d : Nat)
    (ha : a∈A) (hb : b∈A) (hc : c∈A) (hd : d∈A) :
    quartetTag u a b c d=quartetTag t a b c d := by
  apply quartetTag_congr_queries
  have hsub : ∀ x∈[a,b,c,d], x∈A := by simpa using And.intro ha (And.intro hb (And.intro hc hd))
  intro x hx y hy z hz
  exact rootTag_prune A t u hp x y z (hsub x hx) (hsub y hy) (hsub z hz)

/-- Every changed quartet in actual labeled trees contains a changed rooted
triplet, with the source's original query order and tag definitions. -/
theorem quartet_query_witness (n : Nat) (t u : Tree Nat)
    (ht : onLabels n t) (hu : onLabels n u) (quad : List Nat)
    (hquad : quad∈choose 4 (List.range n)) (different : tag t quad≠tag u quad) :
    ∃ tri∈choose 3 quad, tag t tri≠tag u tri := by
  have hs := (mem_choose 4 _ _).mp hquad
  obtain ⟨a,b,c,d,rfl⟩ := List.length_eq_four.mp hs.2
  have proper : [a,b,c,d].Nodup := List.nodup_range.sublist hs.1
  let A : Finset Nat := [a,b,c,d].toFinset
  have ha : a∈A := by simp [A]
  have hb : b∈A := by simp [A]
  have hc : c∈A := by simp [A]
  have hd : d∈A := by simp [A]
  have hsub : A⊆Finset.range n := by
    intro x hx
    exact Finset.mem_range.mpr (List.mem_range.mp (hs.1.subset (List.mem_toFinset.mp hx)))
  obtain ⟨v,hv,hvc,hvn⟩ := backbone_restriction n t ht A hsub ⟨a,ha⟩
  obtain ⟨w,hw,hwc,hwn⟩ := backbone_restriction n u hu A hsub ⟨a,ha⟩
  have hvp : (labels v).Perm [a,b,c,d] := by
    apply (List.perm_ext_iff_of_nodup hvn proper).mpr
    intro x
    rw [← mem_clade,hvc]
    exact List.mem_toFinset
  have hwp : (labels w).Perm [a,b,c,d] := by
    apply (List.perm_ext_iff_of_nodup hwn proper).mpr
    intro x
    rw [← mem_clade,hwc]
    exact List.mem_toFinset
  have hdiff : quartetTag v a b c d≠quartetTag w a b c d := by
    rw [quartetTag_prune A t v hv a b c d ha hb hc hd,
      quartetTag_prune A u w hw a b c d ha hb hc hd]
    exact different
  have hwitness := quartet_witness_named v w a b c d proper hvp hwp hdiff
  rcases hwitness with h | h | h | h
  · refine ⟨[b,c,d],by simp [choose],?_⟩
    simpa only [tag,rootTag_prune A t v hv b c d hb hc hd,
      rootTag_prune A u w hw b c d hb hc hd] using h
  · refine ⟨[a,c,d],by simp [choose],?_⟩
    simpa only [tag,rootTag_prune A t v hv a c d ha hc hd,
      rootTag_prune A u w hw a c d ha hc hd] using h
  · refine ⟨[a,b,d],by simp [choose],?_⟩
    simpa only [tag,rootTag_prune A t v hv a b d ha hb hd,
      rootTag_prune A u w hw a b d ha hb hd] using h
  · refine ⟨[a,b,c],by simp [choose],?_⟩
    simpa only [tag,rootTag_prune A t v hv a b c ha hb hc,
      rootTag_prune A u w hw a b c ha hb hc] using h

end QuartetApprox
