module

public import ReticulateTargets.Stuck

set_option autoImplicit false

@[expose] public section

namespace ReticulateTargets
open Finset Relation

namespace Network

noncomputable section

open scoped Classical

variable {N M B H P T : Network} {x y z u v w a b r : ℕ}


lemma Stuck.not_child (s : N.Stuck) (c : N.TreeChild) : False := by
  let U := N.nodes.filter fun i => N.outDegree i = 2
  have r : N.root ∈ U := mem_filter.mpr ⟨root_mem _,c.1.root_two s.1⟩
  obtain ⟨v,hv,maximal⟩ := c.1.clean.farthest ⟨_,r⟩
  obtain ⟨m,d⟩ := mem_filter.mp hv
  have leaf {w} (p : N.Before v w) (j : w ∈ N.nodes) (n : N.inDegree w = 1) :
      w ∈ N.leaves := by
    have z : N.outDegree w ≠ 2 := fun e => maximal w (mem_filter.mpr ⟨j,e⟩) p
    have := c.1.degrees j
    exact mem_leaf.mpr ⟨j,by omega⟩
  obtain ⟨y,ey,iy⟩ := c.2 v m (by omega)
  have f := mem_children.mp ey
  have l := leaf f.path f.right iy
  obtain ⟨w,ne,g⟩ := other_child d f
  rcases binary_child c.1 g with j|ret
  · have z := leaf g.path g.right j
    have t : N.PickAt (w,y) (v,w) :=
      ⟨ne.symm,z,l,v,v,g.leaf_column c.1 z,f.leaf_column c.1 l,.inl ⟨rfl,rfl⟩⟩
    exact t.changes (s.2 _)
  obtain ⟨x,ex,ix⟩ := c.2 w g.right (by rw [ret_degree c.1 ret];decide)
  have q := mem_children.mp ex
  have a := leaf (g.path.tail q) q.right ix
  have xy : x ≠ y := by
    intro eq
    subst x
    exact c.1.clean.ne g ((parents_unique.mp (q.leaf_column c.1 l) v).mp f)
  have t : N.PickAt (x,y) (v,w) := ⟨xy,a,l,w,v,q.leaf_column c.1 a,f.leaf_column c.1 l,
    .inr ⟨(c.1.clean.ne g).symm,(mem_ret.mp ret).2,g,rfl⟩⟩
  exact t.changes (s.2 _)

end
end Network

namespace Proof
open Network

/-- Above level one a nontrivial display has no effective pick (`thm:hereditary`). -/
theorem stuck_display (N : Network) (h : N.Binary) (hi : ¬LevelOne N) :
    ∃ M : Network, Subnetwork N M ∧ M.arcs ≠ ∅ ∧ (∀ p, M.pick p = M) ∧
      (∀ S, (M.reduce S).arcs ≠ ∅) ∧ ¬M.TreeChild := by
  obtain ⟨M,d,s⟩ := high_obstruction h hi
  exact ⟨M,d.sub h,s.1,s.2,s.blocks,s.not_child⟩

/-- Hereditary orchard and hereditary tree-child coincide with level one (`thm:hereditary`). -/
theorem hereditary_iff (N : Network) (h : N.Binary) :
    ((∀ M, Subnetwork N M → ∃ S, MinimalReduction M S) ↔ LevelOne N) ∧
    ((∀ M, Subnetwork N M → M.TreeChild) ↔ LevelOne N) := by
  by_cases l : LevelOne N
  · refine ⟨iff_of_true ?_ l,iff_of_true ?_ l⟩
    · intro M m
      obtain ⟨_,_,S,a,_⟩ := level_one_targets_tree_child N M l m
      exact ⟨S,a⟩
    exact fun M m => (level_one_targets_tree_child N M l m).2.1
  obtain ⟨M,m,_,_,bad,tc⟩ := stuck_display N h l
  exact ⟨iff_of_false (fun k => by obtain ⟨S,r⟩ := k M m; exact bad S r.2.2) l,
    iff_of_false (fun k => tc (k M m)) l⟩

/-- Full-family covers at arbitrary level (`thm:complete`). -/
theorem full_classification (N : Network) (h : N.Binary) :
    (FiniteCover N false ↔ LevelOne N ∧ ShortArms N) ∧
    ((∃ F, Cover N F true false) ↔ LevelOne N ∧ ShortArms N) ∧
    (FiniteCover N true ↔ N.reticulations = ∅ ∨ RootTriangleOnly N) := by
  have need (s tc : Bool) (e : ∃ F, Cover N F s tc) : LevelOne N := by
    by_contra hi
    obtain ⟨M,m,_,_,bad,_⟩ := stuck_display N h hi
    obtain ⟨F,t⟩ := e
    obtain ⟨S,_,ok⟩ := t.2 M m
    exact bad S ok.1
  refine ⟨⟨fun f => ⟨need false false f,
    (finite_orchard_subnetwork_cover N (need false false f)).mp f⟩,
    fun m => (finite_orchard_subnetwork_cover N m.1).mpr m.2⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro ok
    have l := need true false ok
    obtain ⟨F,t⟩ := ok
    refine ⟨l,(finite_orchard_subnetwork_cover N l).mp ⟨F,t.1,?_⟩⟩
    intro M m
    obtain ⟨S,p,q⟩ := t.2 M m
    exact ⟨S,p,q.1,by simp⟩
  · rintro ⟨l,a⟩
    obtain ⟨_,_,_,_,t,_⟩ := level_one_values N l a
    obtain ⟨F,f,_⟩ := t.1
    exact ⟨F,f⟩
  · exact fun f => (finite_tcs_subnetwork_cover N (need false true f)).mp f
  intro g
  have l : LevelOne N := by
    apply one_hybrid_level h
    intro x m y p
    rcases g with e|⟨a,b,e,_⟩
    · simp [e] at m
    rw [e,mem_singleton] at m p
    exact m.trans p.symm
  exact (finite_tcs_subnetwork_cover N l).mpr g

end Proof
end ReticulateTargets
