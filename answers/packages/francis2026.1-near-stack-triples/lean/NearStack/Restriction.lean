module

public import NearStack.Embedding
public import NearStack.RestrictionDefs

set_option autoImplicit false

@[expose] public section

namespace NearStackProof
open NearStack Finset

private lemma reduction {N : Network} {D : Finset ℤ} {b : ℤ}
    (hN : N.Normal) (hs : N.NoNearSiblings) (h : Cut N D b) :
    N.Reduces (Cut.compact N D) D b := by
  have t := Cut.trim hN hs h
  exact ⟨t.root,t.nodes,t.leaves,t.edges,t.normal,t.siblings,trim_triples hN h t⟩

theorem ordinary_reduction (N : Network) (hN : N.Normal) (hs : N.NoNearSiblings)
    (a b : ℤ) (h : N.Cherry a b) (hb : 2 < N.leaves.card) :
    ∃ p K, rel N.arcs p a ∧ rel N.arcs p b ∧ N.Reduces K {p,b} b := by
  obtain ⟨p,i,c⟩ := cut_cherry hN h hb
  exact ⟨p,_,i.pa,i.pb,reduction hN hs c⟩

theorem retic_reduction (N : Network) (hN : N.Normal) (hs : N.NoNearSiblings)
    (a b g : ℤ) (h : N.OtherParent a b g) :
    ∃ p r c K, rel N.arcs p a ∧ rel N.arcs p r ∧ rel N.arcs g r ∧ rel N.arcs r b ∧
      rel N.arcs g c ∧ N.Reduces K {p,g,r,b} b ∧ K.visible c = N.visible g ∧
      K.inDegree c = 1 ∧ ¬ K.ReticChild c := by
  obtain ⟨p,r,c,i,d⟩ := cut_fork hN hs h
  exact ⟨p,r,c,_,i.pa,i.pr,i.gr,i.rb,i.gc,reduction hN hs d,
    Restore.trimmed_fork hN i (Cut.trim hN hs d) d⟩

theorem unique_attachment (N : Network) (hN : N.Normal) (hs : N.NoNearSiblings)
    (a b g : ℤ) (h : N.OtherParent a b g) :
    ∃ p r K, rel N.arcs p a ∧ rel N.arcs p r ∧ rel N.arcs g r ∧ rel N.arcs r b ∧
      N.Reduces K {p,g,r,b} b ∧
      ∃! c, K.visible c = N.visible g ∧ K.inDegree c = 1 ∧ ¬ K.ReticChild c := by
  obtain ⟨p,r,c,K,pa,pr,gr,rb,_,red,vis,ic,clear⟩ := retic_reduction N hN hs a b g h
  have hk := red.2.2.2.2.1
  refine ⟨p,r,K,pa,pr,gr,rb,red,c,⟨vis,ic,clear⟩,?_⟩
  rintro w ⟨vw,iw,cw⟩
  exact eligible_head_unique K hk w c iw ic cw clear (vw.trans vis.symm)
    (visible_nonempty hk (indegree_node iw))

theorem candidate_visibility (N : Network) (hN : N.Normal) (hs : N.NoNearSiblings)
    (a b g : ℤ) (h : N.OtherParent a b g) :
    NearStackProof.Recognition.candidates N a b = N.visible g := by
  obtain ⟨p,r,k⟩ := make_fork h
  exact Recognition.Genuine.candidates_eq k hN hs

theorem representative_test (N : Network) (hN : N.Normal) (hs : N.NoNearSiblings)
    (a b : ℤ) (W : Finset ℤ) (c : ℤ) :
    NearStackProof.Recognition.Test N a b W c ↔
      ∃ g, N.OtherParent a b g ∧ W = N.visible g ∧ c ∈ W := by
  constructor
  · intro t
    obtain ⟨g,h⟩ := t.recognize hN hs
    refine ⟨g,h,(weak_candidate_unique N hN a b g h W).mp ?_,t.chosen⟩
    refine ⟨⟨c,t.chosen⟩,?_,?_,?_⟩
    · intro x hx
      obtain ⟨xl,xa,xb⟩ := t.inside _ hx
      simp [xl,xa,xb]
    · intro x hx y hy
      obtain ⟨xl,_,xb⟩ := t.inside _ hx
      obtain ⟨yl,hy⟩ := mem_sdiff.mp hy
      simp only [mem_insert,not_or] at hy
      exact ⟨(t.other x hx y yl hy.2 hy.1).triple t.right xl yl xb.symm,
        fun k => t.forbid _ hx (Recognition.of_triple k)⟩
    intro x hx y hy _ k
    exact t.exclude _ hx _ hy (Recognition.of_triple k)
  rintro ⟨g,h,rfl,hc⟩
  obtain ⟨p,r,k⟩ := make_fork h
  exact Recognition.Genuine.true_test k hN hs hc

end NearStackProof
