module

public import NearStack.RecNoSibling

set_option autoImplicit false

@[expose] public section

namespace NearStackProof
open NearStack Relation Finset
namespace Recognition

variable {N M : Network} {A B : Finset Arc} {p q r t u v w x y z a b c d g i j : ℤ} {W : Finset ℤ}

lemma Test.recognize (h : Test N a b W c) (hN : N.Normal) (hs : N.NoNearSiblings) :
    N.ReticCherry a b := by
  obtain ⟨r,e⟩ := leaf_parent hN h.right h.left h.ne.symm
  have hr : r ∈ N.retics := by
    by_contra hn
    obtain ⟨_,_,s⟩ := sibling_of hN h e hn
    exact s.impossible hN hs h
  obtain ⟨p,q,k⟩ := pivot_of hr
  have hb : b ∈ N.visible r := (visible_iff hN h.right (tail_node e)).mpr
    (fun _ ha => .single (switch_keep ha e (leaf_in hN h.right (head_nonroot hN e))))
  have out (x) (hx : x ∈ N.leaves) (xb : x ≠ b) : ¬ R N.arcs r x := by
    intro rx
    obtain ⟨w,f,t⟩ := rx.cases_head.resolve_left (retic_not_leaf hN hr hx).symm
    exact xb (leaf_last h.right (child_eq (retic_out hN hr) f e ▸ t)).symm
  have hc := h.chosen
  obtain ⟨cl,ca,cb⟩ := h.inside _ hc
  have bound : ∀ y ∈ N.visible p, ∀ u ∈ N.visible q, ¬ Pair N y u a ∧ ¬ Pair N y u c := by
    intro y hy u hu
    have yb : y ≠ b := fun he => k.outside hN hy (he ▸ visible_below hN hb)
    have ub : u ≠ b := fun he => k.swap.outside hN hu (he ▸ visible_below hN hb)
    have n := k.span hN hy hu hb
    have yl := vis_leaf hN hy
    have ul := vis_leaf hN hu
    exact ⟨fun t => n (h.outA _ yl _ ul yb ub t),fun t => n (h.outC _ yl _ ul yb ub t)⟩
  rcases k.junction (S:=fun y => y = a) hN hb h.left cl ca.symm
      (out _ h.left h.ne) (out _ cl cb) (h.forbid _ hc) bound h.all with hp|hq
  · exact ⟨q,h.ne,h.left,h.right,p,r,hr,k.one hN hs h.left hp,e,k.fst,k.snd,k.ne⟩
  exact ⟨p,h.ne,h.left,h.right,q,r,hr,k.swap.one hN hs h.left hq,e,k.snd,k.fst,k.ne.symm⟩

end Recognition

open Recognition

/-- `thm:recognition` The test uses the least label of the candidate set as representative. -/
theorem recognition (N : Network) (hN : N.Normal) (hs : N.NoNearSiblings) (a b : ℤ) :
    N.ReticCherry a b ↔ NearStackProof.Recognition.Accepts N a b := by
  unfold Accepts
  dsimp only
  refine ⟨?_,fun h => h.recognize hN hs⟩
  rintro ⟨g,t⟩
  obtain ⟨p,r,k⟩ := make_fork t
  rw [Genuine.candidates_eq k hN hs]
  have he := visible_nonempty hN (tail_node k.gr)
  apply Genuine.true_test k hN hs
  rw [pick,dite_eq_left he]
  exact min'_mem _ he

namespace Recognition

lemma retic_transfer {N M : Network} {a b : ℤ} (hN : N.Normal) (hM : M.Normal)
    (hn : N.NoNearSiblings) (hm : M.NoNearSiblings)
    (he : N.leaves = M.leaves) (hr : SameTriples N M) (h : N.ReticCherry a b) :
    M.ReticCherry a b := by
  have hw := (recognition N hN hn a b).mp h
  unfold Accepts at hw
  exact (hw.transport hN hM he hr).recognize hM hm

end Recognition
end NearStackProof
