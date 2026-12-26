module
public import FragmentRefinement.Test
public import FragmentRefinement.Color

@[expose] public noncomputable section
namespace FragmentRefinement
open scoped Classical
variable {X : Type*} [DecidableEq X] {C A B : Finset X} {lower h w r : ℝ}
  {tip : X → ℝ} {obs : Observations X} {t l u : DepthTree X}

lemma Realizes.below (z : Realizes C lower tip obs t) : BelowTips C tip obs := by
  induction t generalizing C lower with
  | leaf x h =>
    intro i hi j hj ne
    rw [← z.1,DepthTree.leaves,Finset.mem_singleton] at hi hj
    exact (ne (hi.trans hj.symm)).elim
  | fork h l u il iu =>
    intro i hi j hj ne v e
    by_cases d : h = v
    · rw [← d]
      exact ⟨z.cut_data.1 i hi,z.cut_data.1 j hj⟩
    rw [← z.1,DepthTree.leaves,Finset.mem_union] at hi hj
    rcases hi with hi|hi <;> rcases hj with hj|hj
    · exact il z.children.1 i hi j hj ne v e
    · exact (d (z.cross i hi j hj v e).symm).elim
    · exact (d (z.cross_rev j hj i hi v e).symm).elim
    · exact iu z.children.2 i hi j hj ne v e

omit [DecidableEq X] in
lemma BelowTips.sub (z : BelowTips C tip obs) (s : A ⊆ C) :
    BelowTips A tip obs := fun i hi j hj => z i (s hi) j (s hj)

lemma ConsistentColors.sub (z : ConsistentColors C obs) (s : A ⊆ C) :
    ConsistentColors A obs := by
  intro w
  obtain ⟨B,_,col⟩ := z w
  refine ⟨A ∩ B,Finset.inter_subset_left,?_⟩
  intro i hi j hj ne v e le
  simpa [hi,hj] using col i (s hi) j (s hj) ne v e le

private lemma min_exists
    (h : ∃ i ∈ C, ∃ j ∈ C, i ≠ j ∧ (obs i j).isSome) : ∃ w, KnownMin C obs w := by
  let pairs := (C ×ˢ C).filter fun p => p.1 ≠ p.2 ∧ (obs p.1 p.2).isSome
  have pn : pairs.Nonempty := by
    obtain ⟨i,hi,j,hj,d,e⟩ := h
    exact ⟨(i,j),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi,hj⟩,d,e⟩⟩
  obtain ⟨⟨i,j⟩,m,least⟩ := Finset.exists_min_image pairs
    (fun p => (obs p.1 p.2).getD 0) pn
  obtain ⟨p,ne,q⟩ := Finset.mem_filter.mp m
  obtain ⟨hi,hj⟩ := Finset.mem_product.mp p
  obtain ⟨w,e⟩ := Option.isSome_iff_exists.mp q
  change obs i j = some w at e
  refine ⟨w,⟨i,hi,j,hj,ne,e⟩,?_⟩
  intro a ha b hb ab v eq
  have mem : (a,b) ∈ pairs := Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨ha,hb⟩,ab,by simp [eq]⟩
  simpa [e,eq] using least (a,b) mem

private lemma feasible_cut (two : 2 ≤ C.card) (ok : Clear C lower tip obs)
    (below : BelowTips C tip obs) (color : ConsistentColors C obs) :
    ∃ A r, IsPartitionSide C A ∧ lower < r ∧ CutData C A r tip obs := by
  by_cases d : ∃ w, KnownMin C obs w ∧ ∀ i ∈ C, w < tip i
  · obtain ⟨w,minw,lo⟩ := d
    obtain ⟨i,hi,j,hj,ne,e⟩ := minw.1
    obtain ⟨A,sub,colors⟩ := color w
    have diff : ¬ (i ∈ A ↔ j ∈ A) :=
      fun same => lt_irrefl _ ((colors i hi j hj ne w e le_rfl).mp same)
    refine ⟨A,w,⟨sub,?_⟩,ok.2 i hi j hj ne w e,lo,?_⟩
    · by_cases a : i ∈ A
      · exact ⟨⟨i,a⟩,j,Finset.mem_sdiff.mpr ⟨hj,fun b => diff (iff_of_true a b)⟩⟩
      · exact ⟨⟨j,by by_contra b; exact diff (iff_of_false a b)⟩,i,Finset.mem_sdiff.mpr ⟨hi,a⟩⟩
    · intro a ha b hb ab v eq
      have le := minw.2 a ha b hb ab v eq
      exact ⟨le,colors a ha b hb ab v eq le⟩
  obtain ⟨x,hx,minx⟩ := Finset.exists_min_image C tip (Finset.card_pos.mp (by omega))
  have iso : ∀ i ∈ C, ∀ j ∈ C, i ≠ j → ∀ v, obs i j = some v → tip x ≤ v := by
    intro i hi j hj ne v eq
    obtain ⟨w,minw⟩ := min_exists (C := C) (obs := obs) ⟨i,hi,j,hj,ne,by simp [eq]⟩
    by_contra! lt
    exact d ⟨w,minw,fun a ha => (lt_of_le_of_lt (minw.2 i hi j hj ne v eq) lt).trans_le (minx a ha)⟩
  obtain ⟨r,lt,high⟩ := ok.raise
  have other : (C \ {x}).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hx),Finset.card_singleton]
    omega
  refine ⟨{x},r,⟨Finset.singleton_subset_iff.mpr hx,Finset.singleton_nonempty _,other⟩,lt,high.1,?_⟩
  intro i hi j hj ne v eq
  have lv := high.2 i hi j hj ne v eq
  obtain ⟨vi,vj⟩ := below i hi j hj ne v eq
  have xv := iso i hi j hj ne v eq
  have ni : i ≠ x := fun e => vi.not_ge (e.symm ▸ xv)
  have nj : j ≠ x := fun e => vj.not_ge (e.symm ▸ xv)
  simp [ni,nj,lv,lv.le]

private lemma construct (ne : C.Nonempty) (ok : Clear C lower tip obs)
    (below : BelowTips C tip obs) (color : ConsistentColors C obs) :
    ∃ tree, Realizes C lower tip obs tree := by
  induction C using Finset.strongInductionOn generalizing lower with
  | _ C ih =>
    by_cases two : 2 ≤ C.card
    · obtain ⟨A,r,p,lt,d⟩ := feasible_cut two ok below color
      obtain ⟨x,hx⟩ := p.2.1
      obtain ⟨y,hy⟩ := p.2.2
      have sa : A ⊂ C := Finset.ssubset_def.mpr
        ⟨p.1,fun e => (Finset.mem_sdiff.mp hy).2 (e (Finset.mem_sdiff.mp hy).1)⟩
      have sb : C \ A ⊂ C := Finset.ssubset_def.mpr
        ⟨Finset.sdiff_subset,fun e => (Finset.mem_sdiff.mp (e (p.1 hx))).2 hx⟩
      have right : Clear (C \ A) r tip obs := d.clip Finset.sdiff_subset
        (fun _ hi _ hj => iff_of_false (Finset.mem_sdiff.mp hi).2 (Finset.mem_sdiff.mp hj).2)
      obtain ⟨l,hl⟩ := ih A sa p.2.1 (d.clip p.1 (fun _ hi _ hj => iff_of_true hi hj))
        (below.sub p.1) (color.sub p.1)
      obtain ⟨u,hu⟩ := ih _ sb p.2.2 right (below.sub Finset.sdiff_subset)
        (color.sub Finset.sdiff_subset)
      refine ⟨_,hl.paste hu lt (Finset.disjoint_left.mpr fun _ m n =>
        (Finset.mem_sdiff.mp n).2 m) (Finset.union_sdiff_of_subset p.1) ?_⟩
      intro i hi j hj v hv
      obtain ⟨hj,na⟩ := Finset.mem_sdiff.mp hj
      have diff : i ≠ j := by rintro rfl; contradiction
      rcases hv with e|e
      · obtain ⟨le,iff⟩ := d.2 i (p.1 hi) j hj diff v e
        exact (le.eq_or_lt.resolve_right (fun k => na ((iff.mpr k).mp hi))).symm
      · obtain ⟨le,iff⟩ := d.2 j hj i (p.1 hi) diff.symm v e
        exact (le.eq_or_lt.resolve_right (fun k => na ((iff.mpr k).mpr hi))).symm
    have pos := Finset.card_pos.mpr ne
    obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp (show C.card = 1 by omega)
    refine ⟨.leaf i (tip i),rfl,ok.1 _ (Finset.mem_singleton_self _),?_,?_⟩
    · simp [DepthTree.leafHeight]
    · simp

theorem feasible_iff {X : Type*} [DecidableEq X] (C : Finset X) (lower : ℝ)
    (tip : X → ℝ) (obs : Observations X) :
    (∃ tree, Realizes C lower tip obs tree) ↔
      C.Nonempty ∧ Clear C lower tip obs ∧ BelowTips C tip obs ∧ ConsistentColors C obs := by
  constructor
  · rintro ⟨t,z⟩
    exact ⟨z.1 ▸ t.nonempty,z.clear,z.below,threshold_coloring C lower tip obs t z⟩
  · rintro ⟨ne,ok,b,c⟩
    exact construct ne ok b c

end FragmentRefinement
