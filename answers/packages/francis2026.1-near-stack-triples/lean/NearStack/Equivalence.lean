module

public import NearStack.RecReconstruct

set_option autoImplicit false

@[expose] public section

namespace NearStackProof
open NearStack Relation Finset
namespace Restore.Correspond

variable {N M : Network} {f : ℤ → ℤ} {a b c : ℤ}

private lemma send_path {A B : Finset Arc} {x y : ℤ} {φ : ℤ → ℤ}
    (edges : ∀ u v, rel A u v → rel B (φ u) (φ v))
    (h : ReflTransGen (rel A) x y) : ReflTransGen (rel B) (φ x) (φ y) := by
  induction h with
  | refl => exact .refl
  | tail _ e ih => exact ih.tail (edges _ _ e)

lemma send_triple (I : Correspond N M f) (fix : ∀ x ∈ N.leaves, f x = x)
    (h : N.HasTriple a b c) : M.HasTriple a b c := by
  obtain ⟨ab,bc,ac,la,lb,lc,A,v,ha,va,vb,vc⟩ := h
  obtain ⟨F,J,hi⟩ := I.inv
  obtain ⟨B,hb,back⟩ := switch_choose I.right (fun u w => rel A (F u) (F w)) (by
    intro w hw ne
    have hw' : F w ∈ N.nodes := J.bij.mapsTo hw
    have fn : F w ≠ N.root := by
      intro e
      exact ne ((hi.2 hw).symm.trans ((congrArg f e).trans I.root))
    obtain ⟨x,_,ex⟩ := (switch_root I.left ha hw').cases_tail.resolve_left fn
    have ex' : rel N.arcs x (F w) := ha.1 ex
    refine ⟨f x,?_,?_⟩
    · have step := (I.arc x (tail_node ex') _ hw').mp ex'
      rw [hi.2 hw] at step
      exact step
    · rw [hi.1 (tail_node ex')]
      exact ex)
  have forward : ∀ u w, rel A u w → rel B (f u) (f w) := by
    intro u w e
    have e' : rel N.arcs u w := ha.1 e
    have hu := tail_node e'
    have hw := head_node e'
    have hstep := (I.arc _ hu _ hw).mp e'
    obtain ⟨x,_,ex⟩ := (switch_root I.right hb (head_node hstep)).cases_tail.resolve_left
      (head_nonroot I.right hstep)
    have k := back x (f w) ex
    rw [hi.1 hw] at k
    have he : f u = x := (congrArg f (switch_parent I.left ha e k)).trans
      (hi.2 (tail_node (hb.1 ex)))
    rw [he]
    exact ex
  refine ⟨ab,bc,ac,fix _ la ▸ I.leaf la,fix _ lb ▸ I.leaf lb,fix _ lc ▸ I.leaf lc,
    B,f v,hb,?_,?_,?_⟩
  · exact fix _ la ▸ send_path forward va
  · exact fix _ lb ▸ send_path forward vb
  intro t
  have hv : v ∈ N.nodes := by
    rcases va.cases_head with e|⟨x,ex,_⟩
    · exact e.symm ▸ (mem_filter.mp la).1
    · exact tail_node (ha.1 ex)
  rw [← fix _ lc] at t
  have bad := send_path back t
  rw [hi.1 hv,hi.1 (mem_filter.mp lc).1] at bad
  exact vc bad

end Restore.Correspond

theorem iso_triples (N M : Network) (hN : N.Normal) (hM : M.Normal)
    (iso : N.Isomorphic M) : SameTriples N M := by
  obtain ⟨f,hf,fix,arc⟩ := iso
  have I : Restore.Correspond N M f := ⟨hN,hM,hf,arc⟩
  obtain ⟨F,J,hi⟩ := I.inv
  have invFix : ∀ x ∈ M.leaves, F x = x := fun x hx =>
    (fix _ (J.leaf hx)).symm.trans (hi.2 (mem_filter.mp hx).1)
  exact fun _ _ _ => ⟨I.send_triple fix,J.send_triple invFix⟩

theorem conjecture_one_four (N M : Network) (hN : N.Normal) (hM : M.Normal)
    (hn : N.NoNearSiblings) (hm : M.NoNearSiblings) (he : N.leaves = M.leaves) :
    SameTriples N M ↔ N.Isomorphic M := by
  exact ⟨reconstruction N M hN hM hn hm he,iso_triples N M hN hM⟩

end NearStackProof
