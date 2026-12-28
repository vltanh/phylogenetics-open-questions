module

public import CoupledClusters.Wiring

set_option autoImplicit false

@[expose] public section

namespace CoupledClustersChallenge
open CoupledClusters
noncomputable section
open Finset
open scoped Classical

variable {P : Profile} {K : Template} {t : Row}
variable {i j k c d x : ℕ} {a b z : V} {U S B D E J : Finset V} {F : Family}
variable {T : Plan P K} {keep : ℕ → Bool → Prop} {s : Bool}

lemma children_desc {A : Finset Arc} {X : Finset ℕ} (h : a ∉ tips X) :
    desc A X a = (post A a).biUnion (desc A X) := by
  ext x
  rw [mem_desc,mem_biUnion]
  constructor
  · rintro ⟨hx,p⟩
    rcases p.cases_head with e|⟨u,m,q⟩
    · exact (h (e.symm ▸ mem_tips.mpr hx)).elim
    exact ⟨u,mem_post.mpr m,mem_desc.mpr ⟨hx,q⟩⟩
  rintro ⟨u,m,k⟩
  exact ⟨(mem_desc.mp k).1,.head (mem_post.mp m) (mem_desc.mp k).2⟩

lemma flow_unique {N : Graph} {X : Finset ℕ} {A : Finset Arc} (n : Loose N X)
    (s : A ⊆ N.arcs) (f : V → Finset ℕ)
    (leaf : ∀ x ∈ X, f (.inl x) = {x})
    (branch : ∀ u ∈ N.vertices, u ∉ tips X → f u = (post A u).biUnion f) :
    ∀ u ∈ N.vertices, desc A X u = f u := by
  intro u hu
  by_contra wrong
  let bad := N.vertices.filter (fun a => desc A X a ≠ f a)
  obtain ⟨d,hd⟩ := n.height
  obtain ⟨a,m,max⟩ := exists_max_image bad d ⟨u,mem_filter.mpr ⟨hu,wrong⟩⟩
  obtain ⟨ha,ne⟩ := mem_filter.mp m
  apply ne
  by_cases t : a ∈ tips X
  · obtain ⟨x,hx,rfl⟩ := tip_form t
    rw [leaf x hx]
    ext y
    rw [mem_desc,mem_singleton]
    refine ⟨?_,by rintro rfl; exact ⟨hx,.refl⟩⟩
    intro p
    rcases p.2.cases_head with e|⟨z,g,_⟩
    · exact (Sum.inl.inj e).symm
    have zero := card_eq_zero.mp ((n.outs _ ha).2.mpr t)
    exact (notMem_empty _ (zero ▸ mem_post.mpr (s g))).elim
  rw [children_desc t,branch a ha t]
  refine biUnion_congr rfl ?_
  intro b hb
  have e := s (mem_post.mp hb)
  exact by_contra fun no => not_le_of_gt (hd _ e) (max b
    (mem_filter.mpr ⟨(n.ends _ e).2,no⟩))

lemma wired_mass (T : Plan P K) (t : Row) (h : Entry T c D) :
    desc (wiring T (rowKeep K t)) P.taxa (localV c D) = mass P K t c D := by
  obtain ⟨f,g,q⟩ := valuation T (region P K t) (mass P K t)
  refine Eq.trans (flow_unique (wired_loose T) (wired_switch T t).1 f ?_ ?_ _ h.mem) (q c D h)
  · intro x hx
    have e := q _ _ (tip_valid T hx)
    rw [label_local,mass,singleton_biUnion,block_tip,ite_eq_left ⟨hx,rfl⟩] at e
    exact e
  intro a ha nt
  rcases point_cases ha with ⟨i,mi,rfl⟩|⟨i,S,v,rfl⟩
  · rw [plug_out _ mi,singleton_biUnion,g,q _ _ (root_valid T mi),region_mass]
  rw [q _ _ v]
  by_cases big : 2 ≤ S.card
  · obtain ⟨E,he,J,hj,dis,eq⟩ := (T.sound _ v.1).split _ v.2 big
    rw [branch_out v big he hj dis eq,biUnion_insert,singleton_biUnion,
      q _ _ ⟨v.1,he⟩,q _ _ ⟨v.1,hj⟩,← eq]
    exact union_biUnion
  obtain ⟨b,rfl⟩ := card_eq_one.mp
    (Nat.le_antisymm (Nat.le_of_lt_succ (lt_of_not_ge big)) (card_pos.mpr v.nonempty))
  rcases symbol_cases (v.inclusion (mem_singleton_self b)) with
    ⟨x,hx,_,rfl⟩|⟨j,p,r,s,rfl,rfl⟩
  · exact (nt (by rw [label_local,mem_tips]; exact hx)).elim
  rw [mass,singleton_biUnion,block_slot,← port,port_out _ p r]
  by_cases k : K.choice t j = s
  · rw [ite_eq_left (show rowKeep K t j s from k),singleton_biUnion,g]
    exact ite_eq_left ⟨⟨p,r,congrArg _ k⟩,k⟩
  rw [ite_eq_right (show ¬ rowKeep K t j s from k),biUnion_empty]
  exact ite_eq_right fun eq => k eq.2

end
end CoupledClustersChallenge
