module

public import NearStack.RestoreMap

set_option autoImplicit false

@[expose] public section

namespace NearStackProof

open NearStack Finset Relation

open Restore

lemma restore_fork_visible {N M K L : Network} {a b p g r c p' g' r' c' : ℤ}
    (hN : N.Normal) (hM : M.Normal) (h : CutFork N a b p g r c) (h' : CutFork M a b p' g' r' c')
    (hk : Trim N K {p,g,r,b} b) (hl : Trim M L {p',g',r',b} b)
    (cut : Cut N {p,g,r,b} b) (cut' : Cut M {p',g',r',b} b)
    (iso : K.Isomorphic L) (hv : N.visible g = M.visible g') : N.Isomorphic M := by
  obtain ⟨f,hf,fix,his⟩ := iso
  have i : Correspond K L f := ⟨hk.normal,hl.normal,hf,his⟩
  obtain ⟨vk,ik,ck⟩ := trimmed_fork hN h hk cut
  obtain ⟨vl,il,cl⟩ := trimmed_fork hM h' hl cut'
  have hc := indegree_node ik
  have he : L.visible (f c) = L.visible c' :=
    (i.visible hc fix).trans (vk.trans (hv.trans vl.symm))
  have eq : f c = c' := eligible_head_unique L hl.normal (f c) c'
    ((i.degree hc).symm.trans ik) il (i.child hc ck) cl he
    (visible_nonempty hl.normal (hf.mapsTo hc))
  exact restore_fork hN hM h h' hk hl f hf fix his eq

end NearStackProof
