module

public import AnchoredHybrids.Region

set_option autoImplicit false

@[expose] public section

namespace AnchoredHybridsDraft

open Finset Relation

namespace Proof

variable {V : Type*} [DecidableEq V] {g h : DAG V} {u v w x y z a b c : V}
  {W S T : Finset V}

open scoped Classical

noncomputable def remnant (g : DAG V) (S : Finset V) (u a b : V) :=
  S.filter fun x => x = u ∨ ¬ Avoid2 g a b u x

namespace Region

variable (r : Region g W S u a b)
include r

lemma stay : u ∈ remnant g S u a b :=
  mem_filter.mpr ⟨r.inside,.inl rfl⟩

omit r in
lemma miss (hx : x ∈ remnant g S u a b) (ne : x ≠ u) :
    ¬ Avoid2 g a b u x :=
  (mem_filter.mp hx).2.resolve_left ne

lemma previous (hx : x ∈ remnant g S u a b) (p : Edge g x u) : x = a := by
  by_contra hne
  have hnb : x ≠ b := by
    rintro rfl
    exact r.right (antisymm_down (.single p) r.ub)
  exact miss hx (edge_ne p) (.single ⟨⟨r.left.symm,r.right.symm⟩,⟨hne,hnb⟩,.inr p⟩)

variable [Fintype V] (fr : Frame g W S)
include fr

lemma keep_left : a ∈ remnant g S u a b := by
  obtain ⟨_,e,_⟩ := (ReflTransGen.cases_head r.au).resolve_left r.left
  exact mem_filter.mpr ⟨(fr.active e).1,.inr fun h => (avoid_end r.left r.right h).1 rfl⟩

lemma smaller (hu : Hybrid g u) : remnant g S u a b ⊂ S := by
  refine Finset.ssubset_def.mpr ⟨filter_subset _ _,?_⟩
  intro h
  obtain ⟨x,y,p,q,ne⟩ := hybrid_edge_iff.mp hu
  exact ne ((r.previous (h (fr.active p).1) p).trans (r.previous (h (fr.active q).1) q).symm)

lemma barrier : Barrier g (remnant g S u a b) u := by
  intro x y z e p q hn
  by_cases hx : x = u
  · exact .inl hx
  by_cases hy : y = u
  · exact .inr hy
  obtain ⟨mx,my⟩ := thin_inside e
  have hz := fr.active.on_path (mem_filter.mp mx).1 p
  have hz' : Avoid2 g a b u z := by_contra fun t => hn (mem_filter.mpr ⟨hz,.inr t⟩)
  have va := miss mx hx
  have vb := miss my hy
  have hl := path_meets p (a:=a) (b:=b) (fun t => va (Walk.join hz' (Walk.flip t)))
  have hr := path_meets q (a:=a) (b:=b) (fun t => vb (Walk.join hz' t))
  obtain ⟨az,zb⟩ := r.bounds fr hz hz'
  obtain ⟨na,nb⟩ := avoid_end r.left r.right hz'
  have xa := (hl.resolve_right (fun k => nb (antisymm_down zb k.2))).1
  have by' := (hr.resolve_left (fun k => na (antisymm_down k.1 az))).2
  rcases gap_cases e r.stay (down xa r.au) (down r.ub by') with he | he
  · exact (hx he.symm).elim
  exact (hy he.symm).elim

lemma becomes_plain : ¬ Hybrid (thin g (remnant g S u a b)) u := by
  have unique (v : V) (e : Edge (thin g (remnant g S u a b)) v u) : v = a := by
    have out := miss (thin_inside e).1 (edge_ne e)
    have path := path_meets (thin_down e) (a:=a) (b:=b) (fun t => out (Walk.flip t))
    have va := (path.resolve_right (fun k => r.right (antisymm_down k.2 r.ub))).1
    exact ((gap_cases e (r.keep_left fr) va r.au).resolve_right r.left).symm
  intro hu
  obtain ⟨x,y,p,q,ne⟩ := hybrid_edge_iff.mp hu
  exact ne ((unique _ p).trans (unique _ q).symm)

lemma impossible (hu : Hybrid g u) : False := by
  apply fr.minimal _ (r.smaller fr hu) _ ((r.barrier fr).slim (r.becomes_plain fr))
  exact fun v hv => mem_filter.mpr ⟨fr.marks hv,.inr (r.out v hv)⟩

end Region

lemma Frame.majority [Fintype V] (fr : Frame g W S) (hu : u ∈ S)
    (hw : u ∉ W) (hh : Hybrid g u) : ∃ t ∈ W ×ˢ W ×ˢ W, Majority g t u := by
  obtain ⟨x,hx,_,_,p,_⟩ := fr.between u hu
  have l : Linked g u x := Walk.flip (directed_walk p (fun _ _ _ => trivial))
  rcases majority_or_region hw hx l with hm | ⟨a,b,ha,hb,cut⟩
  · exact hm
  rcases orient fr hu ha hb cut with region | region <;> exact (region.impossible fr hh).elim

end Proof

end AnchoredHybridsDraft
