module
public import WeightedLoss.Search
public import WeightedLoss.Reach

@[expose] public section
namespace WeightedLoss

lemma local_split {g : Gene} {h : Host} {i : ℕ} (p : LocalSplit g h i) : SplitAt g h i := by
  obtain ⟨s,hs,k,e,a,b,u,v⟩ := p
  obtain ⟨ys,y⟩ := accessible e
  exact ⟨s,hs,_,⟨k,ys,y,a,b,rfl⟩,List.mem_append_right _ u,List.mem_append_right _ v⟩

theorem local_termination (g : Gene) (h : Host) : ∃ A k, LocalSearch g h A k := by
  by_cases e : LocalReady g h
  · exact ⟨_,_,.stop e⟩
  unfold LocalReady at e
  push Not at e
  obtain ⟨s,hs,w⟩ := e
  obtain ⟨k,d,a,b⟩ := hs.1
  obtain ⟨i,p⟩ := w k d a b
  have he : LocalSplit g h i := ⟨s,hs,k,d,a,b,p⟩
  obtain ⟨_,_,u⟩ := local_termination g (h.assign i false)
  obtain ⟨_,_,v⟩ := local_termination g (h.assign i true)
  exact ⟨_,_,.branch he u v⟩
termination_by h.vars.card
decreasing_by all_goals exact smaller (local_split he) _

theorem local_refinement {g : Gene} {h : Host} {A : Set Score} {k : ℕ}
    (hc : Covered h) (e : LocalSearch g h A k) : Search g h A k := by
  induction e with
  | stop p =>
    apply Search.stop
    intro s hs
    obtain ⟨j,hj,a,b,c⟩ := p s hs
    obtain ⟨θ,ht⟩ := (consistent_iff _).mp c
    obtain ⟨ys,y,v⟩ := hc j hj θ
    exact ⟨_,⟨j,ys,y,a,b,rfl⟩,(consistent_iff _).mpr ⟨θ,(satisfied_append ..).mpr ⟨v,ht⟩⟩⟩
  | branch p _ _ u v =>
    exact .branch (local_split p) (u (assign_covered hc _ _)) (v (assign_covered hc _ _))

theorem network_search {V : Type*} (d : Network V) (g : Gene) (A : Set Score) (k : ℕ)
    (e : LocalSearch g (d.unfolding d.root) A k) :
    A = pareto (displayed g (d.unfolding d.root)) ∧
      k + 1 ≤ 2^((d.unfolding d.root).vars.card + 1) := by
  have h := local_refinement (network_covered d) e
  exact ⟨search_exact h,search_calls h⟩

end WeightedLoss
