module

public import LevelOneTriples.KWPairs

set_option autoImplicit false

@[expose] public section

namespace LevelOneTriples

open Witness KW KW.Frame KW.N Finset

/-- `thm:fixed` A binary normal realization using at most k units of indegree excess.
Each ordered caterpillar descends from the fork at index zero. -/
theorem k_witness (k : ℕ) (hk : 2 ≤ k) (O : Finset Taxon) (c : Taxon → Bool)
    (h : Auxiliary O c) :
    ∃ G, Binary G (kTaxa k O) ∧ Normal G ∧ KGlobal G k ∧ KForces G k O ∧ Ordered G O c := by
  obtain ⟨D,A⟩ := arrange O c h
  let F : KW.Frame := ⟨D,k,hk⟩
  have a : Arranged F.toOrderData O c := A
  have hs : F.Sound := ⟨O,c,a⟩
  obtain ⟨⟨i,hi,ex⟩,⟨j,hj,ey⟩⟩ := KW.Frame.anchor_indices h a
  refine ⟨F.graph,KW.Frame.binary a,KW.Frame.normal hs,budget hs,?_,KW.Frame.ordered a⟩
  refine ⟨lanes hs h a,links hs h a,?_,?_,?_,?_,?_,?_⟩
  · intro x hx y hy ne
    obtain ⟨l,hl,el⟩ := KW.Frame.locate a hx
    obtain ⟨r,hr,er⟩ := KW.Frame.locate a hy
    exact tip_pair hs hl hr el er ne
  · intro m hm x hx
    obtain ⟨l,hl,el⟩ := KW.Frame.locate a (mem_union_right _ hx)
    by_cases e : m = 0
    · subst m
      exact tip_pair hs hi hl ex el (h.2.2.1 _ hx).1.symm
    exact side_pair hs hm (Nat.pos_of_ne_zero e) hl el
  · intro m hm x hx
    obtain ⟨l,hl,el⟩ := KW.Frame.locate a (mem_union_right _ hx)
    exact drop_pair hs hm hl el
  · intro x hx hh
    have he := (KW.Frame.ordered a .a (by simp) .b (by simp) x (mem_union_right _ hx) hh).1
    simp [h.1,h.2.1] at he
  · intro x hx
    obtain ⟨l,hl,el⟩ := KW.Frame.locate a (mem_union_right _ hx)
    exact KW.Frame.bottom_right hs hi hl ex el
  · intro m hm x hx
    obtain ⟨l,hl,el⟩ := KW.Frame.locate a (mem_union_right _ hx)
    by_cases e : m = 0
    · subst m
      exact KW.Frame.bottom_left hs hl hi el ex
    exact apart hs hm (Nat.pos_of_ne_zero e) hl el

end LevelOneTriples
