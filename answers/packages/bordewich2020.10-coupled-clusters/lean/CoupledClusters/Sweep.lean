module

public import CoupledClusters.Paths

set_option autoImplicit false

@[expose] public section

namespace CoupledClustersChallenge
open CoupledClusters
noncomputable section
open Finset
open scoped Classical

variable {N : Graph} {X : Finset ℕ} {A : Finset Arc} {u v w z : V} {x : ℕ}
variable {C D : Finset ℕ}

@[simp] lemma label_singleton (x : ℕ) : labelOf {x} = .inl x := by
  unfold labelOf
  split
  next h => exact congrArg Sum.inl (singleton_inj.mp h.choose_spec).symm
  next h => exact (h ⟨x,rfl⟩).elim

@[simp] lemma label_eq : labelOf C = labelOf D ↔ C = D := by
  refine ⟨?_, congrArg labelOf⟩
  unfold labelOf
  split <;> split
  · next h j =>
    intro e
    exact h.choose_spec.trans ((congrArg singleton (Sum.inl.inj e)).trans j.choose_spec.symm)
  · exact fun e => nomatch e
  · exact fun e => nomatch e
  · exact fun e => Encodable.encode_injective (Sum.inr.inj e)

@[simp] lemma project_eq : project A X u = project A X v ↔ desc A X u = desc A X v := label_eq

lemma swept_vertex :
    v ∈ (swept N A X).vertices ↔ ∃ u ∈ live N A X, project A X u = v := mem_image

lemma swept_arc :
    (u,v) ∈ (swept N A X).arcs ↔ ∃ a b, (a,b) ∈ A ∧ (desc A X b).Nonempty ∧
      desc A X b ⊂ desc A X a ∧ project A X a = u ∧ project A X b = v := by
  simp only [swept, mem_image, Prod.exists, mem_filter, Prod.mk.injEq, and_assoc]

lemma swept_edge_verts (n : net N X) (s : switching N A) {e : Arc}
    (h : e ∈ (swept N A X).arcs) :
    e.1 ∈ (swept N A X).vertices ∧ e.2 ∈ (swept N A X).vertices := by
  rcases e with ⟨u,v⟩
  obtain ⟨a,b,he,hb,lt,rfl,rfl⟩ := swept_arc.mp h
  have h' := arc_vertices n (s.1 he)
  exact ⟨swept_vertex.mpr ⟨_, mem_filter.mpr ⟨h'.1, hb.mono lt.1⟩, rfl⟩,
    swept_vertex.mpr ⟨_, mem_filter.mpr ⟨h'.2, hb⟩, rfl⟩⟩

lemma swept_tip (n : net N X) (s : switching N A) (hx : x ∈ X) :
    Sum.inl x ∈ (swept N A X).vertices := by
  have e := on_tip n s hx
  exact swept_vertex.mpr ⟨.inl x, mem_filter.mpr ⟨n.2.1 (mem_tips.mpr hx),
    e.symm ▸ singleton_nonempty x⟩, by rw [project,e,label_singleton]⟩

lemma swept_only (h : Sum.inl x ∈ (swept N A X).vertices) : x ∈ X := by
  obtain ⟨u,_,e⟩ := swept_vertex.mp h
  rw [project, ← label_singleton x, label_eq] at e
  exact sub_desc A X u (by rw [e]; exact mem_singleton_self _)

lemma swept_root (n : net N X) (s : switching N A) (hx : X.Nonempty) :
    (swept N A X).root ∈ (swept N A X).vertices := by
  exact swept_vertex.mpr ⟨N.root, mem_filter.mpr ⟨root_mem n, (root_desc n s).symm ▸ hx⟩,
    by rw [project,root_desc n s]; rfl⟩

lemma projected_path (p : reaches A u v) (hv : (desc A X v).Nonempty) :
    reaches (swept N A X).arcs (project A X u) (project A X v) := by
  induction p with
  | refl => exact .refl
  | @tail a b p e ih =>
    have sub : desc A X b ⊆ desc A X a := along (.single e)
    have before := ih (hv.mono sub)
    by_cases same : desc A X b = desc A X a
    · rw [project_eq.mpr same]
      exact before
    exact before.tail (swept_arc.mpr ⟨a,b,e,hv,Finset.ssubset_iff_subset_ne.mpr ⟨sub,same⟩,rfl,rfl⟩)

lemma swept_path_desc (p : reaches (swept N A X).arcs u v) (hu : u = labelOf C)
    (hv : v = labelOf D) : D ⊆ C := by
  induction p generalizing D with
  | refl => exact (label_eq.mp (hv.symm.trans hu)).subset
  | tail _ e ih =>
    obtain ⟨a,b,_,_,lt,ha,hb⟩ := swept_arc.mp e
    rw [← label_eq.mp (hb.trans hv)]
    exact lt.1.trans (ih ha.symm)

lemma swept_desc (n : net N X) (s : switching N A) (u : V) :
    desc (swept N A X).arcs X (project A X u) = desc A X u := by
  ext x
  rw [mem_desc]
  constructor
  · rintro ⟨_,p⟩
    exact swept_path_desc p (C := desc A X u) rfl (label_singleton x).symm (mem_singleton_self _)
  · intro h
    obtain ⟨hx,p⟩ := mem_desc.mp h
    have e := on_tip n s hx
    have q := projected_path (N := N) p (e.symm ▸ singleton_nonempty x)
    rw [show project A X (.inl x) = .inl x from by rw [project,e,label_singleton]] at q
    exact ⟨hx,q⟩

lemma swept_reach (n : net N X) (s : switching N A) (hv : v ∈ (swept N A X).vertices) :
    reaches (swept N A X).arcs (swept N A X).root v := by
  obtain ⟨u,h,rfl⟩ := swept_vertex.mp hv
  obtain ⟨hu,live⟩ := mem_filter.mp h
  have p := projected_path (N := N) (root_reach n s hu) live
  rw [show project A X N.root = labelOf X from by rw [project,root_desc n s]] at p
  exact p

lemma swept_clades (n : net N X) (s : switching N A) :
    clades (swept N A X) (swept N A X).arcs X = clades N A X := by
  ext C
  simp only [clades, mem_filter, mem_image, swept_vertex]
  constructor
  · rintro ⟨⟨v,⟨u,h,rfl⟩,rfl⟩,hc⟩
    rw [swept_desc n s] at *
    exact ⟨⟨u,(mem_filter.mp h).1,rfl⟩,hc⟩
  · rintro ⟨⟨u,hu,rfl⟩,h,ne⟩
    have pos := card_pos.mp (show 0 < (desc A X u).card by omega)
    exact ⟨⟨_,⟨u,mem_filter.mpr ⟨hu,pos⟩,rfl⟩,swept_desc n s u⟩,h,ne⟩

end
end CoupledClustersChallenge
