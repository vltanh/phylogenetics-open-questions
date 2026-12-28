module

public import NearStack.RecProxy

set_option autoImplicit false

@[expose] public section

namespace NearStackProof
open NearStack Relation Finset
namespace Recognition

variable {N M : Network} {A B : Finset Arc} {p q r t u v w x y z a b c d g i j : ℤ} {W : Finset ℤ}

namespace Genuine
variable (k : Fork N a b p r g) (hN : N.Normal)
include k hN

lemma moveC (hs : N.NoNearSiblings) (hc : c ∈ N.visible g)
    (hx : x ∈ N.leaves) (hy : y ∈ N.leaves) (xb : x ≠ b) (yb : y ≠ b)
    (h : Pair N c x y) :
    Pair N b x y ∨ ∃ w ∈ N.visible g, Pair N c x w := by
  obtain ⟨A,ha,v,vc,vx,vy⟩ := h
  by_cases hw : ∃ w ∈ N.visible g, ¬ R A v w
  · obtain ⟨w,hw,t⟩ := hw
    exact .inr ⟨w,hw,A,ha,v,vc,vx,t⟩
  left
  rcases common_end hN ha vc (visible_switch hN ha hc) with vg|gv
  · exact insert_b k hN k.gr hx hy xb yb ha vg vx vy
  refine insert_b k hN k.gr hx hy xb yb ha .refl (gv.trans vx) ?_
  intro gy
  obtain ⟨w,gq,i,clear⟩ := (show Pivot N r g p from ⟨k.ret,k.gr,k.pr,k.sep.symm⟩).side hN hs
  have vq := sweep hN ha i clear (v:=v) (fun w h =>
    by_contra fun hn => hw ⟨w,child_visible hN gq i h,hn⟩)
  have qr : w ≠ r := by rintro rfl; have := (mem_filter.mp k.ret).2; omega
  obtain ⟨u,e,t⟩ := gy.cases_head.resolve_left (fun he => no_leaf_edge (he ▸ hy) k.gr)
  have og := (Fork.ordinary_parent hN k.gr k.pr k.sep.symm k.ret).2
  rcases binary_children og gq k.gr qr (ha.1 e) with f|f
  · exact vy (vq.trans (f ▸ t))
  exact not_r k hN hy yb (f ▸ reach_lift ha.1 t)

lemma pullA (hc : c ∈ N.visible g) (hx : x ∈ N.leaves) (xb : x ≠ b)
    (h : Pair N b x c) : Pair N a x b := by
  by_cases he : x = a
  · subst x
    exact Pair.echo hN k.left k.ne
  exact of_triple (k.transfer hN hc he (h.triple k.right hx (vis_leaf hN hc) xb.symm))

lemma true_test (hs : N.NoNearSiblings) (hc : c ∈ N.visible g) : Test N a b (N.visible g) c := by
  have weak := k.true_weak hN
  have vp : a ∈ N.visible p := (visible_iff hN k.left (tail_node k.pa)).mpr
    (fun _ ha => .single (k.leaf_a hN ha))
  refine ⟨k.ne,k.left,k.right,hc,fun _ => weak_out weak,fun _ => all k hN,
    fun _ hc _ hy hw yb => of_triple (k.display_bc hN hc hy hw yb),?_,?_,
    fun _ hx _ hy => replace_out k hN k.pr vp hx hy,
    fun _ hx _ hy => replace_out k hN k.gr hc hx hy,
    fun _ hx _ hy => moveA k hN hx hy,
    fun _ hx _ hy => moveC k hN hs hc hx hy,
    fun _ hx => pullA k hN hc hx,fun _ hx => pullC k hN hc hx⟩
  · intro c hc t
    exact k.no_ac hN hc (t.triple k.left (vis_leaf hN hc) k.right (weak_out weak hc).2.1.symm)
  · intro c hc w hw h
    exact weak.2.2.2 _ hc _ hw h.swap.diff
      (h.triple k.right (vis_leaf hN hc) (vis_leaf hN hw) (weak_out weak hc).2.2.symm)

lemma candidates_eq (hs : N.NoNearSiblings) : candidates N a b = N.visible g := by
  classical
  have possible (c) (hc : c ∈ N.visible g) : Possible N a b c := by
    have test := true_test k hN hs hc
    obtain ⟨cl,ca,cb⟩ := test.inside _ hc
    exact ⟨cl,ca,cb,test.forbid c hc⟩
  ext c
  rw [candidates,mem_filter]
  constructor
  · rintro ⟨_,⟨cl,_,cb,_⟩,h⟩
    by_contra nc
    obtain ⟨w,hw⟩ := visible_nonempty hN (tail_node k.gr)
    exact h _ (possible w hw) (of_triple (k.display_bc hN hw cl nc cb))
  intro hc
  refine ⟨vis_leaf hN hc,possible _ hc,?_⟩
  rintro x ⟨xl,_,xb,n⟩ p
  exact n (pullA k hN hc xl xb p)

end Genuine

end Recognition
end NearStackProof
