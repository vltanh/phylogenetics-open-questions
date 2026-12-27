module
public import FragmentRefinement.Restriction
public import FragmentRefinement.Unique

@[expose] public noncomputable section
namespace FragmentRefinement
open scoped Classical
variable {X : Type*} [DecidableEq X] {C A B : Finset X} {lower h w r : ℝ}
  {tip : X → ℝ} {obs : Observations X} {t l u : DepthTree X}

def CutData (C A : Finset X) (r : ℝ) (tip : X → ℝ) (obs : Observations X) : Prop :=
  (∀ i ∈ C, r < tip i) ∧
  ∀ i ∈ C, ∀ j ∈ C, i ≠ j → ∀ v, obs i j = some v →
    r ≤ v ∧ ((i ∈ A ↔ j ∈ A) ↔ r < v)

lemma Realizes.cut_data (z : Realizes C lower tip obs (.fork h l u)) :
    CutData C l.leaves h tip obs := by
  have ab : l.leaves ∪ u.leaves = C := z.1
  have hd : Disjoint l.leaves u.leaves := z.2.1.2.1
  obtain ⟨a,b⟩ := z.children
  rw [← ab]
  constructor
  · intro i hi
    exact (Finset.mem_union.mp hi).elim (a.tip_above i) (b.tip_above i)
  intro i hi j hj ne v eq
  rcases Finset.mem_union.mp hi with il|iu <;> rcases Finset.mem_union.mp hj with jl|ju
  · have d := a.obs_above i il j jl ne v eq
    simp [il,jl,d,d.le]
  · simp [z.cross i il j ju v eq,il,Finset.disjoint_right.mp hd ju]
  · simp [z.cross_rev j jl i iu v eq,jl,Finset.disjoint_right.mp hd iu]
  · have d := b.obs_above i iu j ju ne v eq
    simp [Finset.disjoint_right.mp hd iu,Finset.disjoint_right.mp hd ju,d,d.le]

omit [DecidableEq X] in
lemma CutData.clip (d : CutData C A r tip obs) (sub : B ⊆ C)
    (same : ∀ i ∈ B, ∀ j ∈ B, i ∈ A ↔ j ∈ A) : Clear B r tip obs :=
  ⟨fun i hi => d.1 i (sub hi), fun i hi j hj ne v eq =>
    (d.2 i (sub hi) j (sub hj) ne v eq).2.mp (same i hi j hj)⟩

lemma CutData.build (d : CutData C A r tip obs)
    (p : IsPartitionSide C A) (lt : lower < r) (z : Realizes C w tip obs t) :
    RootSplit C A lower tip obs := by
  have left := d.clip p.1 (fun _ hi _ hj => iff_of_true hi hj)
  have right : Clear (C \ A) r tip obs := d.clip Finset.sdiff_subset
    (fun _ hi _ hj => iff_of_false (Finset.mem_sdiff.mp hi).2 (Finset.mem_sdiff.mp hj).2)
  obtain ⟨l,hl⟩ := z.project p.1 p.2.1 left
  obtain ⟨u,hu⟩ := z.project Finset.sdiff_subset p.2.2 right
  refine ⟨p,r,l,u,hl.1,hu.1,hl.paste hu lt (Finset.disjoint_left.mpr fun _ m n =>
    (Finset.mem_sdiff.mp n).2 m)
    (Finset.union_sdiff_of_subset p.1) ?_⟩
  intro i hi j hj v hv
  obtain ⟨hj,na⟩ := Finset.mem_sdiff.mp hj
  have ne : i ≠ j := by rintro rfl; contradiction
  rcases hv with e|e
  · obtain ⟨le,iff⟩ := d.2 i (p.1 hi) j hj ne v e
    exact (le.eq_or_lt.resolve_right (fun lt => na ((iff.mpr lt).mp hi))).symm
  · obtain ⟨le,iff⟩ := d.2 j hj i (p.1 hi) ne.symm v e
    exact (le.eq_or_lt.resolve_right (fun lt => na ((iff.mpr lt).mpr hi))).symm

omit [DecidableEq X] in
lemma CutData.classify (d : CutData C A r tip obs) :
    EarlySplit C A obs ∨ BoundColoring C A tip obs r := by
  by_cases h : EarlySplit C A obs
  · exact .inl h
  unfold EarlySplit at h
  push Not at h
  obtain ⟨i,hi,j,hj,ne,v,e,diff⟩ := h
  obtain ⟨le,iff⟩ := d.2 i hi j hj ne v e
  have rv := le.eq_or_lt.resolve_right (fun x => by have := iff.mpr x; tauto)
  refine .inr ⟨⟨⟨i,hi,j,hj,ne,by rw [rv]; exact e⟩,?_⟩,d.1,?_⟩
  · exact fun i hi j hj ne v e => (d.2 i hi j hj ne v e).1
  · exact fun i hi j hj ne v e => (d.2 i hi j hj ne v e).2

theorem characterize_root_split {X : Type*} [DecidableEq X] (C A : Finset X) (lower : ℝ)
    (tip : X → ℝ) (obs : Observations X) (hSym : SymmetricData obs)
    (hReal : ∃ tree, Realizes C lower tip obs tree) :
    RootSplit C A lower tip obs ↔
      IsPartitionSide C A ∧ (EarlySplit C A obs ∨ ∃ w, BoundColoring C A tip obs w) := by
  have _ := hSym
  obtain ⟨t,z⟩ := hReal
  constructor
  · rintro ⟨p,h,l,u,rfl,_,k⟩
    exact ⟨p,k.cut_data.classify.imp_right (fun d => ⟨h,d⟩)⟩
  rintro ⟨p,q|⟨w,d⟩⟩
  · obtain ⟨r,lt,c⟩ := z.clear.raise
    have cut : CutData C A r tip obs := by
      refine ⟨c.1,?_⟩
      intro i hi j hj ne v e
      have lt := c.2 i hi j hj ne v e
      exact ⟨lt.le,iff_of_true (q i hi j hj ne v e) lt⟩
    exact cut.build p lt z
  · obtain ⟨i,hi,j,hj,ne,e⟩ := d.1.1
    have cut : CutData C A w tip obs := ⟨d.2.1,fun a ha b hb ab v eq =>
      ⟨d.1.2 a ha b hb ab v eq,d.2.2 a ha b hb ab v eq⟩⟩
    exact cut.build p (z.obs_above i hi j hj ne w e) z

end FragmentRefinement
