module

public import ComparableLadder.Contract

@[expose] public section

namespace ComparableLadder

namespace Net
open Proof
open scoped Classical

variable {N : Net} {S T : Set ℕ} {u v w t p q r x y z a b c d l : ℕ}

namespace Peel
variable {D : Set ℕ} (h : N.Peel D b) (H : N.normal)

theorem edge_step (h₁ : (N.erase D b).edge x y) : ∃ z, N.edge x z := by
  obtain ⟨_,_,z,e,_⟩ := h₁
  exact ⟨z,e⟩

theorem grow (H : N.normal) (e : (N.erase D b).edge x y) :
    N.rank x < N.rank y := by
  obtain ⟨_,_,u,e,rfl|⟨_,f⟩⟩ := e
  · exact H.growth e
  exact (H.growth e).trans (H.growth f)

include h

theorem source (e : (N.erase D b).edge x y) (f : (N.erase D b).edge u y)
    (hn : x ≠ u) : N.edge x y := by
  obtain ⟨_,hy,i,hi,rfl|⟨hd,he⟩⟩ := e
  · exact hi
  obtain ⟨hu,_,j,hj,rfl|⟨hk,hf⟩⟩ := f
  · obtain ⟨_,hv,_⟩ := h.frontier hd hy he
    exact (hu ((parent_eq hv.1 he hj) ▸ hd)).elim
  obtain ⟨hu,hv,_⟩ := h.frontier hd hy he
  have hij := parent_eq hv.1 he hf
  subst j
  exact (hn (parent_eq hu hi hj)).elim

theorem old_retic (hr : (N.erase D b).retic r) : N.retic r := by
  obtain ⟨x,y,e,f,hn⟩ := hr
  exact ⟨x,y,h.source e f hn,h.source f e hn.symm,hn⟩

theorem keep_edge (e : N.edge x y) (hr : N.retic y) (hy : y ∉ D) :
    (N.erase D b).edge x y := by
  have hx : x ∉ D := fun h₁ => (h.frontier h₁ hy e).2.1.1 hr
  exact skip hx hy e

theorem new_retic (hr : N.retic r) (hr' : r ∉ D) : (N.erase D b).retic r := by
  obtain ⟨x,y,e,f,hn⟩ := hr
  have h₁ : N.retic r := ⟨x,y,e,f,hn⟩
  exact ⟨x,y,h.keep_edge e h₁ hr',h.keep_edge f h₁ hr',hn⟩

theorem same_edge (e : (N.erase D b).edge x y) (hr : N.retic y) : N.edge x y := by
  obtain ⟨_,hy,i,hi,rfl|⟨hd,he⟩⟩ := e
  · exact hi
  exact ((h.frontier hd hy he).2.1.1 hr).elim

theorem restore (e : (N.erase D b).edge x y) (f : N.edge y z) (hr : N.retic z) :
    N.edge x y := by
  obtain ⟨_,hy,i,hi,rfl|⟨hd,he⟩⟩ := e
  · exact hi
  exact ((h.frontier hd hy he).2.1.2 z f hr).elim

theorem segment_out (hx : x ∉ D) (e : N.edge x u) :
    ∃ v, v ∉ D ∧ N.segment D u v := by
  by_cases hu : u ∈ D
  · obtain ⟨v,hv,f⟩ := h.continue_at hx e hu
    exact ⟨v,hv,Or.inr ⟨hu,f⟩⟩
  exact ⟨u,hu,Or.inl rfl⟩

theorem functional (hv : v ∉ D) (hu : u ∉ D) (e : N.segment D x v)
    (f : N.segment D x u) : v = u := by
  rcases e with rfl|⟨hd,he⟩
  · exact f.resolve_right fun g => hv g.1
  rcases f with rfl|⟨_,hf⟩
  · exact (hu hd).elim
  exact (h.frontier hd hv he).2.2.2 u hu hf

theorem apart (H : N.normal) (hy : y ∉ D) (a : N.edge x u) (c : N.edge x v)
    (g : N.segment D u y) (k : N.segment D v y) : u = v := by
  rcases g with rfl|⟨hu,eg⟩ <;> rcases k with rfl|⟨hv,ek⟩
  · rfl
  · exact (no_back H c (parent_eq (h.frontier hv hy ek).2.1.1 a ek ▸ reaches.refl _ _)).elim
  · exact (no_back H a (parent_eq (h.frontier hu hy eg).2.1.1 c eg ▸ reaches.refl _ _)).elim
  exact parent_eq (h.frontier hu hy eg).2.1.1 eg ek

theorem branches (H : N.normal) (e : (N.erase D b).edge x y)
    (hn : ¬ (N.erase D b).retic x) : ∃ z, (N.erase D b).pair x y z := by
  obtain ⟨hx,hy,u,a,g⟩ := e
  obtain ⟨v,p⟩ := H.binary a (fun hr => hn (h.new_retic hr hx))
  obtain ⟨z,hz,k⟩ := h.segment_out hx p.right
  refine ⟨z,⟨hx,hy,u,a,g⟩,⟨hx,hz,v,p.right,k⟩,?_,?_⟩
  · rintro rfl
    exact p.ne (h.apart H hy a p.right g k)
  rintro i ⟨_,hi,j,ej,gj⟩
  rcases p.only _ ej with rfl|rfl
  · exact .inl (h.functional hi hy gj g)
  exact .inr (h.functional hi hz gj k)

theorem sibling (H : N.normal) (e : (N.erase D b).pair x y z)
    (hz : (N.erase D b).retic z) : ¬ (N.erase D b).retic y := by
  have hr := h.old_retic hz
  have ez := h.same_edge e.right hr
  intro hy
  have hf := h.old_retic hy
  have ey := h.same_edge e.left hf
  obtain ⟨v,p⟩ := H.binary ez (not_parent H hr ez)
  have he := (p.only _ ey).resolve_left e.ne
  subst v
  exact H.child p.symm hr hf

theorem child_arc (H : N.normal) (e : (N.erase D b).edge x y)
    (hr : (N.erase D b).retic x) : ¬ (N.erase D b).retic y := by
  intro hy
  have h₁ := h.old_retic hy
  exact H.unstack (h.same_edge e h₁) (h.old_retic hr) h₁

theorem tree_witness (H : N.normal) {x : ℕ} (hx : x ∉ D) (hr : N.reaches N.root x) :
    ∃ l ∈ (N.erase D b).X, (N.erase D b).tree x l := by
  by_cases hl : x ∈ N.X
  · exact ⟨x,Finset.mem_erase.mpr ⟨fun h₁ => hx ((h.labels _ hl).mpr h₁),hl⟩,.refl⟩
  obtain ⟨l,hm,ht⟩ := H.visible hr
  obtain ⟨v,ev,_⟩ := ht.first (fun he => hl (he.symm ▸ hm))
  obtain ⟨y,hy,g⟩ := h.segment_out hx ev
  have ey : (N.erase D b).edge x y := ⟨hx,hy,v,ev,g⟩
  have aux : ∃ z, (N.erase D b).edge x z ∧ ¬ (N.erase D b).retic z := by
    by_cases hn : (N.erase D b).retic y
    · obtain ⟨z,ep⟩ := h.branches H ey (fun hu => h.child_arc H ey hu hn)
      exact ⟨z,ep.right,h.sibling H ep.symm hn⟩
    exact ⟨y,ey,hn⟩
  obtain ⟨z,ez,hz⟩ := aux
  have hrz := hr.trans (large (edge_path ez))
  obtain ⟨d,hd,td⟩ := tree_witness H ez.2.1 hrz
  exact ⟨d,hd,(tree.edge ez hz).trans td⟩
termination_by N.X.sup N.rank - N.rank x
decreasing_by
  obtain ⟨i,hi,ti⟩ := H.visible hrz
  have h₁ := ti.reach.inc H
  have h₂ : N.rank i ≤ N.X.sup N.rank := Finset.le_sup (f := N.rank) hi
  have h₃ := grow H ez
  omega

theorem normal (H : N.normal) : (N.erase D b).normal := by
  constructor
  · exact fun e => grow (N := N) (D := D) (b := b) H e
  · rintro u ⟨_,_,x,e,rfl|⟨_,f⟩⟩
    · exact H.first u e
    exact H.first x f
  · intro x y e
    obtain ⟨u,f⟩ := edge_step e
    exact h.short h.keep e.1 (H.rooted f)
  · intro l hl
    exact h.short h.keep (h.kept hl) (H.leaves l (Finset.mem_erase.mp hl).2)
  · intro l hl hr
    exact H.noLeafRetic l (Finset.mem_erase.mp hl).2 (h.old_retic hr)
  · intro p q r e f ne u g
    exact H.parents (h.source e f ne) (h.source f e ne.symm) ne u
      (h.same_edge g (h.old_retic ⟨_,_,e,f,ne⟩))
  · intro l v hl e
    obtain ⟨_,f⟩ := edge_step e
    exact H.terminal (Finset.mem_erase.mp hl).2 f
  · exact fun e hn => h.branches H e hn
  · rintro p u v hp ⟨_,hu,i,ei,gi⟩ ⟨_,hv,j,ej,gj⟩
    have eq := H.single (h.old_retic hp) ei ej
    subst j
    exact h.functional hu hv gi gj
  · exact fun e hr => h.sibling H e hr
  · exact fun e hr => h.child_arc H e hr
  · intro u hu
    have hk : u ∉ D := by
      by_cases he : N.root = u
      · exact he ▸ h.keep
      obtain ⟨w,_,e⟩ := path.back hu he
      exact e.2.1
    exact h.tree_witness H hk (large hu)
  · intro p q r e f ne hr
    exact H.incomparable (h.source e f ne) (h.source f e ne.symm) ne (large hr)
  · intro p q r e f hr hp
    have h₁ := h.old_retic hr
    have h₂ := h.same_edge f h₁
    exact H.separated (h.restore e h₂ h₁) h₂ h₁ (h.old_retic hp)
  · intro p q r s g e hr hs
    have h₁ := h.old_retic hr
    have h₂ := h.old_retic hs
    have f := h.same_edge e h₂
    have a := h.restore g.left f h₂
    have c := h.same_edge g.right h₁
    obtain ⟨v,gt⟩ := H.binary c (not_parent H h₁ c)
    have he := (gt.only q a).resolve_left g.ne
    subst v
    exact (H.comparable gt.symm f h₁ h₂).imp
      (h.short g.right.2.1 e.2.1) (h.short e.2.1 g.right.2.1)

end Peel
end Net
end ComparableLadder
