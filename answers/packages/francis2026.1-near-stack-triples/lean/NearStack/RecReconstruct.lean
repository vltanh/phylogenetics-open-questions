module

public import NearStack.RecRecognize

set_option autoImplicit false

@[expose] public section

namespace NearStackProof
open NearStack Relation Finset
namespace Recognition

variable {N M : Network} {A B : Finset Arc} {p q r t u v w x y z a b c d g i j : ℤ} {W : Finset ℤ}

lemma empty_arcs (hN : N.Normal) (hn : ∀ a b, ¬ N.Cherry a b)
    (hr : ∀ a b, ¬ N.ReticCherry a b) : N.arcs = ∅ := by
  have f : ∀ v ∈ N.nodes, ∀ w, rel N.arcs v w → v ∈ N.retics ∧ w ∈ N.leaves := by
    refine height_induction hN _ ?_
    intro v hv ih w e
    have leaf (x) (ex : rel N.arcs v x) (nx : x ∉ N.retics) : x ∈ N.leaves := by
      refine mem_filter.mpr ⟨head_node ex,?_⟩
      by_contra hx
      obtain ⟨y,ey,_⟩ := hN.2.2.2.2.1 x (head_node ex) hx
      exact nx (ih x ex y ey).1
    obtain ⟨a,ea,ia⟩ := hN.2.2.2.2.1 v hv (out_pos e).ne'
    have la := leaf a ea (fun h => by have := (mem_filter.mp h).2; omega)
    by_cases vr : v ∈ N.retics
    · exact ⟨vr,child_eq (retic_out hN vr) ea e ▸ la⟩
    obtain ⟨r,er,ne⟩ := second_child ea (tree_out hN e vr)
    have rt : r ∈ N.retics := by
      by_contra ht
      exact hn a r ⟨ne.symm,la,leaf r er ht,v,ea,er⟩
    obtain ⟨t,k⟩ := pivot_from rt er
    obtain ⟨b,eb,_⟩ := hN.2.2.2.2.1 r (head_node er)
      (by rw [retic_out hN rt]; decide)
    have lb := (ih r er b eb).2
    have ab : a ≠ b := by
      intro he
      have eq := parent_eq ia ea (show rel N.arcs r a from he ▸ eb)
      exact vr (eq ▸ rt)
    exact (hr a b ⟨t,ab,la,lb,v,r,rt,ea,eb,er,k.snd,k.ne⟩).elim
  apply eq_empty_of_forall_notMem
  rintro ⟨x,y⟩ e
  have rt := (f x (tail_node e) y e).1
  obtain ⟨p,q,k⟩ := pivot_of rt
  exact retic_parent_tree hN k.fst rt (f p (tail_node k.fst) x k.fst).1

lemma empty_iso (he : N.leaves = M.leaves) (hn : N.arcs = ∅) (hm : M.arcs = ∅) :
    N.Isomorphic M := by
  have nr : N.root = M.root := by
    simpa [Network.leaves,Network.nodes,hn,hm,Network.outDegree] using he
  have h : N.nodes = M.nodes := by simp [Network.nodes,hn,hm,nr]
  refine ⟨id,?_,fun _ _ => rfl,fun _ _ _ _ => ?_⟩
  · rw [h]
    exact Set.bijOn_id _
  · simp [rel,hn,hm]

lemma no_least (h : Collision N M)
    (least : ∀ D E : Network, Collision D E → N.leaves.card ≤ D.leaves.card) : False := by
  obtain ⟨hc,hr⟩ := minimal_collision_has_no_shared_cherry N M h least
  obtain ⟨hN,hM,hn,hm,he,t,bad⟩ := h
  have en := empty_arcs hN (fun x y => (hc x y).1)
    (fun x y r => hr x y ⟨r,retic_transfer hN hM hn hm he t r⟩)
  have em := empty_arcs hM (fun x y => (hc x y).2)
    (fun x y r => hr x y ⟨retic_transfer hM hN hm hn he.symm (fun _ _ _ => (t _ _ _).symm) r,r⟩)
  exact bad (empty_iso he en em)

theorem no_collision (N M : Network) : ¬ Collision N M := by
  classical
  intro h
  let P (k : ℕ) := ∃ D E, Collision D E ∧ D.leaves.card = k
  have hP : ∃ k, P k := ⟨_,N,M,h,rfl⟩
  obtain ⟨D,E,hc,he⟩ := Nat.find_spec hP
  exact no_least hc (fun A B h => he ▸ Nat.find_min' hP ⟨A,B,h,rfl⟩)

end Recognition

/-- `thm:reconstruction` Francis and Semple’s Conjecture 1.4 for the switching model. -/
theorem reconstruction (N M : Network) (hN : N.Normal) (hM : M.Normal)
    (hn : N.NoNearSiblings) (hm : M.NoNearSiblings)
    (he : N.leaves = M.leaves) (hr : SameTriples N M) : N.Isomorphic M := by
  by_contra h
  exact Recognition.no_collision N M ⟨hN,hM,hn,hm,he,hr,h⟩

/-- `thm:reconstruction` The census bound follows by restriction. -/
theorem no_small_collision (N M : Network) (_hsize : N.leaves.card ≤ 10) :
    ¬ Collision N M := by
  rintro ⟨hN,hM,hn,hm,he,hr,bad⟩
  exact bad (reconstruction N M hN hM hn hm he hr)

end NearStackProof
