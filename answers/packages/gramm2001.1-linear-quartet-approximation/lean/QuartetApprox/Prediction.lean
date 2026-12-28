module
public import QuartetApprox.EdgeSeparation
public import QuartetApprox.Triples
@[expose] public section
namespace QuartetApprox

theorem rootTag_congr_summaries (t u : Tree Nat) (a b c : Nat)
    (h : summarize (queryColor (Request.mk a b c 0)) t =
      summarize (queryColor (Request.mk a b c 0)) u) :
    rootTag t a b c=rootTag u a b c := by
  have hf : (fun y : Nat => if y=a then Fragment.one 0 else if y=b then Fragment.one 1
      else if y=c then Fragment.one 2 else Fragment.empty)=queryColor (Request.mk a b c 0) := by
    funext y
    rfl
  unfold rootTag
  simp only [hf]
  rw [h]

/-- Restriction followed by the true attachment preserves every anchor query. -/
theorem true_extension_tag (A : Finset Nat) (t B : Tree Nat)
    (unique : (labels t).Nodup) (hp : prune (fun y => decide (y∈A)) t=some B)
    (x : Nat) (present : x∈clade t) (notAnchor : x∉A)
    (tri : List Nat) (length : tri.length=3)
    (supported : ∀ y∈tri, y∈A ∨ y=x) :
    tag (graftAt (truePlace A x t) x B) tri=tag t tri := by
  obtain ⟨a,b,c,rfl⟩ := List.length_eq_three.mp length
  apply rootTag_congr_summaries
  apply true_extension_summary A t B _ unique hp x present notAnchor
  intro y hyA hyx
  by_contra hne
  have hy := (queryColor_nonempty_iff (Request.mk a b c 0) y).mp hne
  have hylist : y∈[a,b,c] := by simpa using hy
  rcases supported y hylist with h | h
  · exact hyA h
  · exact hyx h

/-- Any two different members appear together in one order in the enumerator. -/
theorem pair_in_choose (xs : List Nat) (a b : Nat)
    (ha : a∈xs) (hb : b∈xs) (hab : a≠b) :
    [a,b]∈choose 2 xs ∨ [b,a]∈choose 2 xs := by
  induction xs with
  | nil => simp at ha
  | cons c xs ih =>
    by_cases hca : c=a
    · subst c
      have hbt : b∈xs := (List.mem_cons.mp hb).resolve_left (Ne.symm hab)
      exact Or.inl ((mem_choose 2 _ _).mpr
        ⟨List.cons_sublist_cons.mpr (List.singleton_sublist.mpr hbt),rfl⟩)
    by_cases hcb : c=b
    · subst c
      have hat : a∈xs := (List.mem_cons.mp ha).resolve_left hab
      exact Or.inr ((mem_choose 2 _ _).mpr
        ⟨List.cons_sublist_cons.mpr (List.singleton_sublist.mpr hat),rfl⟩)
    have hat : a∈xs := (List.mem_cons.mp ha).resolve_left (Ne.symm hca)
    have hbt : b∈xs := (List.mem_cons.mp hb).resolve_left (Ne.symm hcb)
    rcases ih hat hbt with h | h
    · exact Or.inl (by simp only [choose]; exact List.mem_append_right _ h)
    · exact Or.inr (by simp only [choose]; exact List.mem_append_right _ h)

theorem sort_swap_tail (x a b : Nat) :
    [x,b,a].mergeSort (·≤·)=[x,a,b].mergeSort (·≤·) := by
  have hp : ([x,b,a].mergeSort (·≤·)).Perm ([x,a,b].mergeSort (·≤·)) :=
    ((List.mergeSort_perm _ _).trans ((List.Perm.swap a b []).cons x)).trans
      (List.mergeSort_perm _ _).symm
  exact hp.eq_of_pairwise' (List.pairwise_mergeSort' (·≤·) _)
    (List.pairwise_mergeSort' (·≤·) _)

def edgeMatches (data : Profile) (B : Tree Nat) (x : Nat) (e : Finset Nat) : Bool :=
  (choose 2 ((clade B).sort (·≤·))).all (fun pair =>
    let q := (x::pair).mergeSort (·≤·)
    tag (graftAt e x B) q == data q)

theorem predict_eq_find (data : Profile) (B : Tree Nat) (x : Nat) :
    predict data B x=((edgeNames B).find? (edgeMatches data B x)).getD (clade B) := rfl

/-- A complete two-anchor prediction table identifies at most one actual edge. -/
theorem edgeMatches_unique (data : Profile) (B : Tree Nat) (x : Nat)
    (unique : (labels B).Nodup) (fresh : x∉clade B)
    (e d : Finset Nat) (he : e∈edgeNames B) (hd : d∈edgeNames B)
    (hme : edgeMatches data B x e=true) (hmd : edgeMatches data B x d=true) : e=d := by
  by_contra different
  obtain ⟨a,ha,b,hb,hab,hneq⟩ := graft_edges_separated B unique e d he hd different x fresh
  have hea := List.all_eq_true.mp hme
  have hda := List.all_eq_true.mp hmd
  have has : a∈(clade B).sort (·≤·) := by simpa using ha
  have hbs : b∈(clade B).sort (·≤·) := by simpa using hb
  rcases pair_in_choose _ a b has hbs hab with hp | hp
  · have h1 := hea [a,b] hp
    have h2 := hda [a,b] hp
    simp only [beq_iff_eq] at h1 h2
    exact hneq (h1.trans h2.symm)
  · have h1 := hea [b,a] hp
    have h2 := hda [b,a] hp
    simp only [beq_iff_eq,sort_swap_tail] at h1 h2
    exact hneq (h1.trans h2.symm)

theorem predict_of_matching_edge (data : Profile) (B : Tree Nat) (x : Nat)
    (unique : (labels B).Nodup) (fresh : x∉clade B)
    (e : Finset Nat) (he : e∈edgeNames B) (matching : edgeMatches data B x e=true) :
    predict data B x=e := by
  rw [predict_eq_find]
  cases hfind : (edgeNames B).find? (edgeMatches data B x) with
  | none => exact False.elim ((List.find?_eq_none.mp hfind e he) matching)
  | some d =>
    simp only [Option.getD_some]
    exact edgeMatches_unique data B x unique fresh d e
      (List.mem_of_find?_eq_some hfind) he (List.find?_some hfind) matching

/-- A wrong prediction has an erroneous input query using two actual anchors. -/
theorem wrong_prediction_pair (A : Finset Nat) (t B : Tree Nat) (data : Profile)
    (unique : (labels t).Nodup) (hp : prune (fun y => decide (y∈A)) t=some B)
    (x : Nat) (present : x∈clade t) (notAnchor : x∉A)
    (wrong : predict data B x≠truePlace A x t) :
    ∃ pair∈choose 2 ((clade B).sort (·≤·)),
      tag t ((x::pair).mergeSort (·≤·))≠data ((x::pair).mergeSort (·≤·)) := by
  have fresh : x∉clade B := by
    rw [clade_of_prune A t B hp]
    exact fun hx => notAnchor (Finset.mem_inter.mp hx).1
  have huniq := prune_nodup _ t B unique hp
  have htrue := truePlace_mem_edges A x t B hp
  by_contra hnone
  push Not at hnone
  apply wrong
  apply predict_of_matching_edge data B x huniq fresh _ htrue
  apply List.all_eq_true.mpr
  intro pair hpair
  have hs := (mem_choose 2 _ _).mp hpair
  have hlength : ((x::pair).mergeSort (·≤·)).length=3 := by
    rw [List.length_mergeSort,List.length_cons,hs.2]
  have hsupport : ∀ y∈(x::pair).mergeSort (·≤·), y∈A ∨ y=x := by
    intro y hy
    have hmem := (List.mergeSort_perm _ _).mem_iff.mp hy
    rcases List.mem_cons.mp hmem with h | h
    · exact Or.inr h
    · have hyB : y∈clade B := by simpa using hs.1.subset h
      exact Or.inl (by rw [clade_of_prune A t B hp] at hyB; exact (Finset.mem_inter.mp hyB).1)
  have htag := true_extension_tag A t B unique hp x present notAnchor _ hlength hsupport
  simp only [beq_iff_eq]
  exact htag.trans (hnone pair hpair)

theorem wrong_prediction_error (m : Nat) (A : Finset Nat) (t B : Tree Nat) (data : Profile)
    (valid : onLabels m t) (hp : prune (fun y => decide (y∈A)) t=some B)
    (x : Nat) (present : x∈Finset.range m) (notAnchor : x∉A)
    (wrong : predict data B x≠truePlace A x t) :
    ∃ tri∈erroneousTriples m data t,
      x∈tri.toFinset ∧ tri.toFinset.erase x⊆A := by
  have hxT : x∈clade t := by simpa [clade_onLabels m t valid] using present
  obtain ⟨pair,hpair,herror⟩ := wrong_prediction_pair A t B data
    (nodup_onLabels m t valid) hp x hxT notAnchor wrong
  let tri := (x::pair).mergeSort (·≤·)
  have hs := (mem_choose 2 _ _).mp hpair
  have pairA : ∀ y∈pair, y∈A ∧ y∈Finset.range m := by
    intro y hy
    have hyB : y∈clade B := by simpa using hs.1.subset hy
    rw [clade_of_prune A t B hp,clade_onLabels m t valid] at hyB
    exact Finset.mem_inter.mp hyB
  have hxpair : x∉pair := fun h => notAnchor (pairA x h).1
  have hnd : (x::pair).Nodup := List.nodup_cons.mpr ⟨hxpair,
    (Finset.sort_nodup _ _).sublist hs.1⟩
  have hquery : tri∈choose 3 (List.range m) := by
    apply sorted_query_mem m 3 _ hnd
    · simp [hs.2]
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact Finset.mem_range.mp present
      · exact Finset.mem_range.mp (pairA y hy).2
  refine ⟨tri,(mem_erroneousTriples m data t tri).mpr ⟨hquery,herror⟩,?_,?_⟩
  · exact List.mem_toFinset.mpr ((List.mergeSort_perm _ _).mem_iff.mpr (by simp))
  · intro y hy
    have hm := (List.mergeSort_perm _ _).mem_iff.mp (List.mem_toFinset.mp (Finset.mem_erase.mp hy).2)
    rcases List.mem_cons.mp hm with h | h
    · exact False.elim ((Finset.mem_erase.mp hy).1 h)
    · exact (pairA y h).1

end QuartetApprox
