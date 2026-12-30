module

public import NearStack.Equivalence
public import NearStack.EmbeddingDefs

set_option autoImplicit false

@[expose] public section

namespace NearStackProof
open NearStack Relation Finset Recognition
namespace Embedded

variable {N : Network} {A : Finset Arc} {s x y : ℤ}

lemma branching (hN : N.Normal) (ha : N.Switching A)
    (xy : ¬ R A x y) (yx : ¬ R A y x) (hs : s ∈ N.nodes)
    (sx : R A s x) (sy : R A s y) :
    ∃ p i j, R A s p ∧ rel A p i ∧ rel A p j ∧ i ≠ j ∧ R A i x ∧ R A j y := by
  revert sx sy
  refine height_induction hN (fun t => R A t x → R A t y →
    ∃ p i j, R A t p ∧ rel A p i ∧ rel A p j ∧ i ≠ j ∧ R A i x ∧ R A j y) ?_ s hs
  intro t _ ih tx ty
  obtain ⟨i,ei,ix⟩ := tx.cases_head.resolve_left (fun e => xy (e ▸ ty))
  obtain ⟨j,ej,jy⟩ := ty.cases_head.resolve_left (fun e => yx (e ▸ tx))
  by_cases h : i = j
  · obtain ⟨p,u,v,ip,k⟩ := ih i (ha.1 ei) ix (h.symm ▸ jy)
    exact ⟨p,u,v,(ReflTransGen.single ei).trans ip,k⟩
  exact ⟨t,i,j,.refl,ei,ej,h,ix,jy⟩

lemma complete (hN : N.Normal) (sub : A ⊆ N.arcs)
    (unique : ∀ u v w, rel A u w → rel A v w → u = v) :
    ∃ B, N.Switching B ∧ A ⊆ B := by
  obtain ⟨B,hb,holds⟩ := switch_choose hN (fun p x => ∀ q, rel A q x → p = q) (by
    intro x hx hn
    by_cases he : ∃ q, rel A q x
    · obtain ⟨q,eq⟩ := he
      exact ⟨q,sub eq,fun p ep => unique _ _ _ eq ep⟩
    obtain ⟨p,ep⟩ := predecessor hN hx hn
    exact ⟨p,ep,fun q eq => (he ⟨q,eq⟩).elim⟩)
  refine ⟨B,hb,?_⟩
  rintro ⟨p,x⟩ e
  have ex : rel N.arcs p x := sub e
  obtain ⟨q,eq⟩ := switched_step hN hb (head_node ex) (head_nonroot hN ex)
  exact holds q x eq p e ▸ eq

end Embedded

theorem embedding_iff (N : Network) (hN : N.Normal) (a b c : ℤ) :
    N.Embeds a b c ↔ N.HasTriple a b c := by
  constructor
  · rintro ⟨ab,bc,ac,la,lb,lc,A,sub,unique,p,i,j,q,k,l,pi,pj,ij,iq,jc,qk,ql,kl,ka,lb'⟩
    obtain ⟨B,hb,hs⟩ := Embedded.complete hN sub unique
    have ic := split_away hN hb (show rel B p i from hs pi) (hs pj) ij (reach_lift hs jc)
    exact ⟨ab,bc,ac,la,lb,lc,B,q,hb,reach_lift hs ((ReflTransGen.single qk).trans ka),
      reach_lift hs ((ReflTransGen.single ql).trans lb'),fun qc => ic ((reach_lift hs iq).trans qc)⟩
  rintro ⟨ab,bc,ac,la,lb,lc,A,v,ha,va,vb,vc⟩
  have cv : ¬ R A c v := fun t => ac (leaf_last lc (reach_lift ha.1 (t.trans va))).symm
  have vn : v ∈ N.nodes := by
    rcases va.cases_head with e|⟨x,ex,_⟩
    · exact e.symm ▸ (mem_filter.mp la).1
    · exact tail_node (ha.1 ex)
  obtain ⟨p,i,j,_,pi,pj,ij,iv,jc⟩ := Embedded.branching hN ha vc cv
    (mem_insert_self _ _) (switch_root hN ha vn) (switch_root hN ha (mem_filter.mp lc).1)
  obtain ⟨q,k,l,vq,qk,ql,kl,ka,lb'⟩ := Embedded.branching hN ha
    (fun t => ab (leaf_last la (reach_lift ha.1 t)))
    (fun t => ab (leaf_last lb (reach_lift ha.1 t)).symm) vn va vb
  exact ⟨ab,bc,ac,la,lb,lc,A,ha.1,fun _ _ _ => switch_parent hN ha,
    p,i,j,q,k,l,pi,pj,ij,iv.trans vq,jc,qk,ql,kl,ka,lb'⟩

theorem embedded_reconstruction (N M : Network) (hN : N.Normal) (hM : M.Normal)
    (hn : N.NoNearSiblings) (hm : M.NoNearSiblings) (he : N.leaves = M.leaves) :
    SameEmbeddings N M ↔ N.Isomorphic M := by
  rw [← conjecture_one_four N M hN hM hn hm he]
  simp only [SameEmbeddings,SameTriples,embedding_iff N hN,embedding_iff M hM]

end NearStackProof
