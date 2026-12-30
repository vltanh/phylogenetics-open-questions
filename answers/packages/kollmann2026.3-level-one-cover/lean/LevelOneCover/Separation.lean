module

public import LevelOneCover.Conflict

set_option autoImplicit false

@[expose] public section

namespace LevelOneCover
open Finset Relation

namespace Network

noncomputable section

open scoped Classical

variable {N M B H T U P Q : Network} {x y z u v w a b r : ℕ}
variable {A : Finset Arc} {Y Z K : Finset ℕ} {p : Pair} {e : Arc} {S I O : List Pair}

lemma show_pair {i j : ℕ}
    (v : u ∈ N.nodes) (e : Y = {i,j,z})
    (a : ReflTransGen (arcRel A) u i) (b : ReflTransGen (arcRel A) u j)
    (no : ¬ReflTransGen (arcRel A) u z) :
    {i,j} ∈ N.hierarchy A Y := by
  rw [hierarchy,mem_erase,mem_image]
  refine ⟨by simp,u,v,?_⟩
  ext w
  simp only [mem_filter,e,mem_insert,mem_singleton]
  grind

lemma ancestor (f : N.E u x) (h : N.Binary) (l : x ∈ N.leaves)
    (a : v ∉ N.leaves) (p : N.Reaches v x) : N.Reaches v u := by
  rcases p.cases_tail with eq|⟨w,q,g⟩
  · exact (a (eq.symm ▸ l)).elim
  exact (parents_unique.mp (f.leaf_column h l) _).mp g ▸ q

namespace Gall
variable (g : N.Gall r)
include g

lemma stem_detour (h : LongShortcut N) :
    ∃ u v w, N.E N.root r ∧ N.E N.root u ∧ N.E u v ∧ N.E v w ∧ N.Before w r := by
  obtain ⟨x,y,u,v,w,e,f,k,d,p⟩ := (long_iff g.binary.clean).mp h
  have yr := g.unique (detour_shape g.binary e f k d p)
  subst y
  have eq : x = N.root := by
    by_contra ne
    have ru := g.nontwin e.left e.not_leaf ne e f g.hybrid_open k.not_leaf
    exact g.binary.clean.acyc _ (ru ▸ (k.path.trans (d.path.trans p)))
  subst x
  exact ⟨_,_,_,e,f,k,d,p⟩

lemma root_removed (f : N.E N.root u) (k : N.E u v)
    (p : N.Before v r) (h : N.E r x)
    (i : N.E u a) (j : N.E v b) (la : a ∈ N.leaves) :
    {b,x} ∈ N.hierarchy (N.trim (N.root,r)).arcs {a,b,x} := by
  have no : ¬(N.trim (N.root,r)).Reaches v a := by
    intro m
    have below : N.Reaches v a := ReflTransGen.mono
      (show (N.trim (N.root,r)).E ≤ N.E from fun _ _ e => (trim_edge.mp e).2) _ _ m
    exact g.binary.clean.no_back k (ancestor i g.binary la j.not_leaf below)
  have jb : (N.trim (N.root,r)).E v b := trim_edge.mpr ⟨fun t =>
    k.nonroot g.binary.clean t.1,j⟩
  have hx : (N.trim (N.root,r)).E r x := trim_edge.mpr ⟨fun t => g.nonroot t.1,h⟩
  have q : (N.trim (N.root,r)).Before v r := tail_erase g.binary.clean f k.desc p
  exact show_pair j.left (by ext; simp;tauto) jb.desc (q.to_reflTransGen.tail hx) no

lemma bottom_removed (e : N.E N.root r) (f : N.E N.root u) (k : N.E u v)
    (h : N.E r x) (i : N.E u a) (j : N.E v b)
    (la : a ∈ N.leaves) (lb : b ∈ N.leaves) (vr : v ≠ r)
    (t : N.PickAt p (w,r)) : {a,b} ∈ (N.pick p).deck {a,b,x} := by
  have d : ({a,b,x} : Finset ℕ) ⊆ N.leaves := by
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨la,lb,g.below h⟩
  rw [g.after_deck t d]
  have m : (N.trim (w,r)).E u a :=
    trim_edge.mpr ⟨fun z => g.hybrid_open (z.2 ▸ la),i⟩
  have n : (N.trim (w,r)).E v b :=
    trim_edge.mpr ⟨fun z => g.hybrid_open (z.2 ▸ lb),j⟩
  have q : (N.trim (w,r)).E u v := trim_edge.mpr ⟨fun z => vr z.2,k⟩
  refine show_pair k.left rfl m.desc (q.desc.tail n) ?_
  intro hit
  have before : (N.trim (w,r)).Reaches u r := by
    rcases ReflTransGen.cases_tail hit with eq|⟨y,j',ey⟩
    · exact (i.not_leaf (eq.symm ▸ g.below h)).elim
    exact (parents_unique.mp (h.leaf_column g.binary (g.below h)) _).mp
      (trim_edge.mp ey).2 ▸ j'
  have wt : N.E w r := (g.first t).2.2.2
  have wn : w ≠ N.root := by
    intro o
    exact g.root_child (o ▸ (g.first t).2.2.1) t.second
  rcases before.cases_tail with eq|⟨z,q',z'⟩
  · subst u;exact j.not_leaf (g.below k)
  obtain ⟨nb,hz⟩ := trim_edge.mp z'
  have eq := (pair_choice g.binary e wt wn.symm hz).resolve_right (fun a => nb ⟨a,rfl⟩)
  subst z
  exact g.binary.clean.no_root_path f (ReflTransGen.mono
    (show (N.trim (w,r)).E ≤ N.E from fun _ _ d => (trim_edge.mp d).2) _ _ q')

lemma not_first (f : N.E u v) (d : v ∉ N.leaves) (vr : v ≠ r)
    (i : N.E u a) (l : a ∈ N.leaves) (s : N.PickAt p e) : p.2 ≠ a := by
  intro eq
  have t : N.E e.1 a := eq ▸ (g.first s).2.2.1
  have m : N.E u r := (parents_unique.mp (i.leaf_column g.binary l) _).mp t ▸
    (g.first s).2.2.2
  have h := mem_children.mpr m
  rw [pair_children g.binary f i (fun o => d (o.symm ▸ l)),mem_insert,mem_singleton] at h
  exact h.elim (Ne.symm vr) (fun o => g.hybrid_open (o.symm ▸ l))

lemma triple (h : LongShortcut N) : TripleObstruction N := by
  obtain ⟨u,v,w,e,f,k,d,p⟩ := g.stem_detour h
  have wr : w ≠ r := fun q => g.binary.clean.acyc _ (q ▸ p)
  have vr : v ≠ r := fun q => g.binary.clean.acyc _ (q ▸ (d.path.trans p))
  have ur : u ≠ r := fun q => g.binary.clean.acyc _ (q ▸ (k.path.trans (d.path.trans p)))
  have wn : w ∉ N.leaves := fun l => wr (leaf_stop l p.to_reflTransGen)
  obtain ⟨x,hx,fx⟩ := g.child
  obtain ⟨a,ha,i⟩ := g.along k (f.nonroot g.binary.clean) ur
  obtain ⟨b,hb,j⟩ := g.along d (k.nonroot g.binary.clean) vr
  have ab := label_ne g.binary i j (g.binary.clean.ne k) ha
  have ax := label_ne g.binary i fx ur ha
  have bx := label_ne g.binary j fx vr hb
  let Y : Finset ℕ := {a,b,x}
  have sub : Y ⊆ N.leaves := insert_subset ha
    (insert_subset hb (singleton_subset_iff.mpr hx))
  have s := g.switch_cut e
  let T := N.prune (N.trim (N.root,r)).arcs Y
  obtain ⟨m,c,z⟩ := s.pruning g.binary sub (insert_nonempty _ _)
  have cy : T.leaves = {a,b,x} := c
  have pair : {b,x} ∈ T.deck T.leaves := by
    rw [cy]
    exact z.symm ▸ g.root_removed f k (d.path.trans p) fx i j ha
  refine ⟨T,m,card_eq_three.mpr ⟨_,_,_,ab,ax,bx,cy⟩,?_⟩
  rintro (_|⟨q,S⟩) row red
  · exact g.nonempty row.2.2
  obtain ⟨⟨t,r'⟩,cut⟩ := row.first
  have r'r : r' = r := (g.first cut).1
  subst r'
  have neq : q.2 ≠ x := by
    have eq := (children_unique.mp (child_of_one (ret_degree g.binary g.hybrid) fx) _).mp
      (g.first cut).2.1
    exact fun y => cut.ne (eq.trans y.symm)
  have no : q.2 ∉ T.leaves := by
    rw [cy,mem_insert,mem_insert,mem_singleton]
    exact not_or.mpr ⟨g.not_first k d.not_leaf vr i ha cut,
      not_or.mpr ⟨g.not_first d wn wr j hb cut,neq⟩⟩
  have other : {a,b} ∈ (N.pick q).deck T.leaves := by
    rw [cy]
    exact g.bottom_removed e f k fx i j ha hb vr cut
  have fail := (g.after cut).conflict (m.tree g.binary) (row.tail g.binary) cy ab ax bx other pair
  have hit := red.1
  rw [reduce_cons,pick_noop (Or.inr (Or.inl no))] at hit
  exact fail hit

end Gall

end
end Network
end LevelOneCover
