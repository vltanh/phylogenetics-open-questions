module
public import FragmentRefinement.Criteria

@[expose] public noncomputable section
namespace FragmentRefinement
open scoped Classical
variable {X : Type*} [DecidableEq X] {C A B : Finset X} {lower h w r : ℝ}
  {tip : X → ℝ} {obs : Observations X} {t l u : DepthTree X}

/-- At every threshold, deeper observed edges are monochromatic and
edges exactly at the threshold change color. -/
theorem threshold_coloring {X : Type*} [DecidableEq X] (C : Finset X)
    (lower : ℝ) (tip : X → ℝ) (obs : Observations X) (t : DepthTree X)
    (z : Realizes C lower tip obs t) (w : ℝ) :
    ∃ A ⊆ C, ∀ i ∈ C, ∀ j ∈ C, i ≠ j → ∀ v, obs i j = some v → w ≤ v →
      ((i ∈ A ↔ j ∈ A) ↔ w < v) := by
  induction t generalizing C lower with
  | leaf x h =>
    refine ⟨C,Finset.Subset.refl _,?_⟩
    intro i hi j hj ne
    rw [← z.1,DepthTree.leaves,Finset.mem_singleton] at hi hj
    exact (ne (hi.trans hj.symm)).elim
  | fork h l u il iu =>
    have ab : l.leaves ∪ u.leaves = C := z.1
    have hd : Disjoint l.leaves u.leaves := z.2.1.2.1
    have hl : l.leaves ⊆ C := ab ▸ Finset.subset_union_left
    have hu : u.leaves ⊆ C := ab ▸ Finset.subset_union_right
    rcases lt_trichotomy w h with d|d|d
    · refine ⟨C,Finset.Subset.refl _,?_⟩
      intro i hi j hj ne v e _
      exact iff_of_true (iff_of_true hi hj) (d.trans_le (z.cut_data.2 i hi j hj ne v e).1)
    · subst w
      exact ⟨l.leaves,hl,fun i hi j hj ne v e _ => (z.cut_data.2 i hi j hj ne v e).2⟩
    obtain ⟨A,ha,ca⟩ := il _ _ z.children.1
    obtain ⟨B,hb,cb⟩ := iu _ _ z.children.2
    have la : ∀ i ∈ l.leaves, i ∈ A ∪ B ↔ i ∈ A := fun i hi => by
      have nb : i ∉ B := fun x => Finset.disjoint_left.mp hd hi (hb x)
      simp [nb]
    have ub : ∀ i ∈ u.leaves, i ∈ A ∪ B ↔ i ∈ B := fun i hi => by
      have na : i ∉ A := fun x => Finset.disjoint_right.mp hd hi (ha x)
      simp [na]
    refine ⟨A ∪ B,Finset.union_subset (ha.trans hl) (hb.trans hu),?_⟩
    intro i hi j hj ne v e le
    rw [← ab,Finset.mem_union] at hi hj
    rcases hi with hi|hi <;> rcases hj with hj|hj
    · rw [la i hi,la j hj]; exact ca i hi j hj ne v e le
    · exact (d.not_ge (le.trans_eq (z.cross i hi j hj v e))).elim
    · exact (d.not_ge (le.trans_eq (z.cross_rev j hj i hi v e))).elim
    · rw [ub i hi,ub j hj]; exact cb i hi j hj ne v e le

lemma Realizes.color (z : Realizes C lower tip obs t)
    (minw : KnownMin C obs w) (tips : ∀ i ∈ C, w < tip i) :
    ∃ A, IsPartitionSide C A ∧ BoundColoring C A tip obs w := by
  obtain ⟨A,sub,col⟩ := threshold_coloring C lower tip obs t z w
  obtain ⟨i,hi,j,hj,ne,e⟩ := minw.1
  have neq : ¬ (i ∈ A ↔ j ∈ A) := fun h => lt_irrefl w ((col i hi j hj ne w e le_rfl).mp h)
  refine ⟨A,⟨sub,?_⟩,minw,tips,fun a ha b hb d v eq =>
    col a ha b hb d v eq (minw.2 a ha b hb d v eq)⟩
  by_cases a : i ∈ A
  · exact ⟨⟨i,a⟩,j,Finset.mem_sdiff.mpr ⟨hj,fun b => neq (iff_of_true a b)⟩⟩
  · exact ⟨⟨j,by by_contra b; exact neq (iff_of_false a b)⟩,i,Finset.mem_sdiff.mpr ⟨hi,a⟩⟩

theorem unique_root_split {X : Type*} [DecidableEq X] (C : Finset X)
    (lower : ℝ) (tip : X → ℝ) (obs : Observations X) (hTwo : 2 ≤ C.card)
    (hSym : SymmetricData obs) (hReal : ∃ tree, Realizes C lower tip obs tree) :
    UniqueSplit C lower tip obs ↔
      componentCount C obs = 1 ∨
        (componentCount C obs = 2 ∧
          ¬ ∃ w, KnownMin C obs w ∧ ∀ i ∈ C, w < tip i) := by
  refine unique_root_split_of C lower tip obs hTwo hSym hReal
    (fun A => characterize_root_split C A lower tip obs hSym hReal) ?_
  obtain ⟨_,z⟩ := hReal
  exact fun _ => z.color

end FragmentRefinement
