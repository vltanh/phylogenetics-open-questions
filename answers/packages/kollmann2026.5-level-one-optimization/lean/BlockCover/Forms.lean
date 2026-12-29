module

public import BlockCover.Values

set_option autoImplicit false

@[expose] public section

namespace BlockCover
open Finset Relation

namespace Network

noncomputable section

open scoped Classical

variable {N M B H : Network} {x y z u v w a b : ℕ} {e : Arc}
variable {r s t : ℕ}

lemma Binary.named (h : N.Binary) (root : M.root = N.root)
    (rows : ∀ u ∈ M.nodes, ∀ v, M.E u v ↔ N.E u v) : M = N := by
  apply edge_ext root
  intro u v
  have all (p : N.Reaches N.root u) : u ∈ M.nodes := by
    induction p with
    | refl => rw [← root];exact root_mem M
    | tail _ f ih => exact ((rows _ ih _).mpr f).right
  exact ⟨fun e => (rows u e.left v).mp e,
    fun e => (rows u (all (h.reachable e.left)) v).mpr e⟩

lemma leaf_none (l : a ∈ N.leaves) : ¬N.E a v := outdeg_zero.mp (mem_leaf.mp l).2 _

lemma E.leaf_ne (f : N.E x a) (l : b ∈ N.leaves) : x ≠ b :=
  fun e => f.not_leaf (e.symm ▸ l)

lemma parent_separate (h : N.Binary) (e : N.E x a) (g : N.E y b)
    (n : x ≠ y) (l : a ∈ N.leaves) : a ≠ b := by
  rintro rfl
  exact n ((parents_unique.mp (e.leaf_column h l) _).mp g).symm

lemma binary_row (h : N.Binary) (e : N.E x a) (g : N.E x b) (n : a ≠ b) :
    N.E x v ↔ v = a ∨ v = b := by
  rw [← mem_children,pair_children h e g n,mem_insert,mem_singleton]

namespace Gall
variable (g : N.Gall r)
include g

lemma triangle_form (f : N.E N.root r) (k : N.E N.root s) (e : N.E s r) :
    ∃ σ : Perm, N = C.ren σ := by
  have b := g.binary
  have rs := b.clean.ne k
  have nr := b.clean.ne f
  have sr := b.clean.ne e
  obtain ⟨a,_,z,_,l,_⟩ := g.side k.right e.not_leaf rs.symm sr
  obtain ⟨y,ly,w⟩ := g.child
  have nd : [N.root,s,r,a,y].Nodup := by
    simp [rs,nr,sr,f.leaf_ne l,f.leaf_ne ly,e.leaf_ne l,e.leaf_ne ly,
      w.leaf_ne l,w.leaf_ne ly,parent_separate b z w sr l]
  obtain ⟨σ,_,_,p⟩ := triangle_ren nd
  have nk := nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at nk
  obtain ⟨⟨_,_,_,_⟩,⟨_,_,_⟩,⟨_,_⟩,_,_⟩ := nk
  refine ⟨_,(p.trans (b.named rfl ?_)).symm⟩
  intro u hu v
  rw [triangle_nodes] at hu
  simp only [mem_insert,mem_singleton] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · rw [binary_row b f k sr.symm]; simp only [triangle,E,arcRel,mem_insert,mem_singleton,Prod.mk.injEq];grind
  · rw [binary_row b e z (w.leaf_ne l)]; simp only [triangle,E,arcRel,mem_insert,mem_singleton,Prod.mk.injEq];grind
  · rw [children_unique.mp (child_of_one (ret_degree b g.hybrid) w)]; simp only [triangle,E,arcRel,mem_insert,mem_singleton,Prod.mk.injEq];grind
  · rw [iff_false_intro (leaf_none l)]; simp only [triangle,E,arcRel,mem_insert,mem_singleton,Prod.mk.injEq];grind
  · rw [iff_false_intro (leaf_none ly)]; simp only [triangle,E,arcRel,mem_insert,mem_singleton,Prod.mk.injEq];grind

lemma diamond_form (f : N.E N.root s) (k : N.E N.root t) (e : N.E s r) (p : N.E t r)
    (st : s ≠ t) : ∃ σ : Perm, N = D.ren σ := by
  have h := g.binary
  have rs := h.clean.ne f
  have rt := h.clean.ne k
  have nr := g.nonroot.symm
  have sr := h.clean.ne e
  have tr := h.clean.ne p
  obtain ⟨a,_,l,_,la,_⟩ := g.side e.left e.not_leaf rs.symm sr
  obtain ⟨b,_,m,_,lb,_⟩ := g.side p.left p.not_leaf rt.symm tr
  obtain ⟨z,lz,w⟩ := g.child
  have nd : [N.root,s,t,r,a,b,z].Nodup := by
    simp [rs,rt,nr,st,sr,tr,f.leaf_ne la,f.leaf_ne lb,f.leaf_ne lz,
      e.leaf_ne la,e.leaf_ne lb,e.leaf_ne lz,p.leaf_ne la,p.leaf_ne lb,p.leaf_ne lz,
      w.leaf_ne la,w.leaf_ne lb,w.leaf_ne lz,parent_separate h l m st la,
      parent_separate h l w sr la,parent_separate h m w tr lb]
  obtain ⟨σ,_,_,_,eq⟩ := diamond_ren nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at nd
  obtain ⟨⟨_,_,_,_,_,_⟩,⟨_,_,_,_,_⟩,⟨_,_,_,_⟩,⟨_,_,_⟩,_,_⟩ := nd
  refine ⟨_,(eq.trans (h.named rfl ?_)).symm⟩
  intro u hu v
  rw [diamond_nodes] at hu
  simp only [mem_insert,mem_singleton] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [binary_row h f k st]; simp only [diamond,E,arcRel,mem_insert,mem_singleton,Prod.mk.injEq];grind
  · rw [binary_row h e l (w.leaf_ne la)]; simp only [diamond,E,arcRel,mem_insert,mem_singleton,Prod.mk.injEq];grind
  · rw [binary_row h p m (w.leaf_ne lb)]; simp only [diamond,E,arcRel,mem_insert,mem_singleton,Prod.mk.injEq];grind
  · rw [children_unique.mp (child_of_one (ret_degree h g.hybrid) w)]; simp only [diamond,E,arcRel,mem_insert,mem_singleton,Prod.mk.injEq];grind
  · rw [iff_false_intro (leaf_none la)]; simp only [diamond,E,arcRel,mem_insert,mem_singleton,Prod.mk.injEq];grind
  · rw [iff_false_intro (leaf_none lb)]; simp only [diamond,E,arcRel,mem_insert,mem_singleton,Prod.mk.injEq];grind
  · rw [iff_false_intro (leaf_none lz)]; simp only [diamond,E,arcRel,mem_insert,mem_singleton,Prod.mk.injEq];grind

lemma shortcut_form (f : N.E N.root s) (k : N.E s t) (e : N.E N.root r) (p : N.E t r)
     : ∃ σ : Perm, N = J.ren σ := by
  have h := g.binary
  have rs := h.clean.ne f
  have st := h.clean.ne k
  have rt := (k.nonroot h.clean).symm
  have nr := g.nonroot.symm
  have sr : s ≠ r := fun d => h.clean.no_back k (d.symm ▸ p.desc)
  have tr := h.clean.ne p
  obtain ⟨a,_,l,_,la,_⟩ := g.side k.left k.not_leaf rs.symm sr
  obtain ⟨b,_,m,_,lb,_⟩ := g.side p.left p.not_leaf rt.symm tr
  obtain ⟨z,lz,w⟩ := g.child
  have nd : [N.root,s,t,r,a,b,z].Nodup := by
    simp [rs,rt,nr,st,sr,tr,f.leaf_ne la,f.leaf_ne lb,f.leaf_ne lz,
      k.leaf_ne la,k.leaf_ne lb,k.leaf_ne lz,p.leaf_ne la,p.leaf_ne lb,p.leaf_ne lz,
      w.leaf_ne la,w.leaf_ne lb,w.leaf_ne lz,parent_separate h l m st la,
      parent_separate h l w sr la,parent_separate h m w tr lb]
  obtain ⟨σ,_,_,_,eq⟩ := shortcut_ren nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at nd
  obtain ⟨⟨_,_,_,_,_,_⟩,⟨_,_,_,_,_⟩,⟨_,_,_,_⟩,⟨_,_,_⟩,_,_⟩ := nd
  refine ⟨_,(eq.trans (h.named rfl ?_)).symm⟩
  intro u hu v
  rw [shortcut_nodes] at hu
  simp only [mem_insert,mem_singleton] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [binary_row h f e sr]; simp only [shortcut,E,arcRel,mem_insert,mem_singleton,Prod.mk.injEq];grind
  · rw [binary_row h k l (p.leaf_ne la)]; simp only [shortcut,E,arcRel,mem_insert,mem_singleton,Prod.mk.injEq];grind
  · rw [binary_row h p m (w.leaf_ne lb)]; simp only [shortcut,E,arcRel,mem_insert,mem_singleton,Prod.mk.injEq];grind
  · rw [children_unique.mp (child_of_one (ret_degree h g.hybrid) w)]; simp only [shortcut,E,arcRel,mem_insert,mem_singleton,Prod.mk.injEq];grind
  · rw [iff_false_intro (leaf_none la)]; simp only [shortcut,E,arcRel,mem_insert,mem_singleton,Prod.mk.injEq];grind
  · rw [iff_false_intro (leaf_none lb)]; simp only [shortcut,E,arcRel,mem_insert,mem_singleton,Prod.mk.injEq];grind
  · rw [iff_false_intro (leaf_none lz)]; simp only [shortcut,E,arcRel,mem_insert,mem_singleton,Prod.mk.injEq];grind


end Gall
end
end Network
end BlockCover
