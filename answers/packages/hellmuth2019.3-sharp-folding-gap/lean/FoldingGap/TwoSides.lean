module

public import FoldingGap.Obstruction

@[expose] public section

noncomputable section
namespace FoldingGap
open Finset
open scoped Classical BigOperators

namespace Valid

variable {V S : Type} {N : Graph V S} {u v w : V} {a b : S}

variable [Fintype V]

theorem before_hybrid (ok : Valid N) (h : Hybrid N u)
    (t : TreePoint N v) (p : Reach N u v) : 3 ≤ trees N := by
  obtain ⟨x,y,j,ne,tx,ty,_,l,r,first⟩ :=
    ok.first_hybrid ((exists_hybrid N).mpr ⟨u,h⟩)
  have diff (a : V) (e : Arc N a j) : a ≠ v :=
    fun eq => ((ok.increases _ _ e).trans_le ((first u h).trans (reach_rank ok p))).ne
      (congrArg N.rank eq)
  exact two_lt_card_iff.mpr ⟨x,y,v,mem_filter.mpr ⟨mem_univ _,tx⟩,
    mem_filter.mpr ⟨mem_univ _,ty⟩,mem_filter.mpr ⟨mem_univ _,t⟩,ne,diff x l,diff y r⟩

theorem split_below (ok : Valid N) {x y z : V} (fork : Fork N z x y)
    (sides : ∀ u, u = x ∨ u = y → ∃ a b, a ≠ b ∧
      Reach N u (N.leaf a) ∧ Reach N u (N.leaf b)) : 3 ≤ trees N := by
  obtain ⟨a,b,d,p,q⟩ := sides x (.inl rfl)
  obtain ⟨c,e,n,r,s⟩ := sides y (.inr rfl)
  obtain ⟨i,ti,xi⟩ := ok.multi.internal_below p q d
  obtain ⟨j,tj,yj⟩ := ok.multi.internal_below r s n
  obtain ⟨u,v,zu,zv,ne,ux,vy⟩ := fork
  have both (a b : V) (e : Arc N z a) (path : Reach N a b) (t : TreePoint N b) :
      TreePoint N a ∨ 3 ≤ trees N := by
    rcases ok.kind a with rfl|⟨c,rfl⟩|l|l
    · exact (ok.no_parent z e).elim
    · rcases path.cases_head with rfl|⟨_,g,_⟩
      · exact (ok.leaf_not_tree c t).elim
      · simp [Arc,ok.leaf_children] at g
    · exact .inl l
    · exact .inr (ok.before_hybrid l t path)
  rcases both u i zu (ux.trans xi) ti with tu|h
  · rcases both v j zv (vy.trans yj) tj with tv|h
    · exact two_lt_card_iff.mpr ⟨z,u,v,mem_filter.mpr ⟨mem_univ _,ok.multi.diversion zu zv ne⟩,
        mem_filter.mpr ⟨mem_univ _,tu⟩,mem_filter.mpr ⟨mem_univ _,tv⟩,
        fun eq => (ok.increases _ _ zu).ne (congrArg _ eq),
        fun eq => (ok.increases _ _ zv).ne (congrArg _ eq),ne⟩
    · exact h
  · exact h


end Valid

end FoldingGap
