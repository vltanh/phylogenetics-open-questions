module

public import LevelOneCover.GallCut

set_option autoImplicit false

@[expose] public section

namespace LevelOneCover
open Finset Relation

namespace Network

noncomputable section

open scoped Classical

variable {N M B H T U P Q : Network} {x y z u v w a b r : ℕ}
variable {A : Finset Arc} {Y Z K : Finset ℕ} {p : Pair} {e : Arc} {S I O : List Pair}

namespace Gall
variable (g : N.Gall r)
include g

lemma bounded (e : N.E N.root r) (h : ¬LongShortcut N) : N.leaves.card ≤ 3 := by
  obtain ⟨x,hx,f⟩ := g.child
  obtain ⟨u,n,c⟩ := other_child (g.binary.root_two g.nonempty) e
  have nu := c.nonroot g.binary.clean
  obtain ⟨a,v,j,k,ha,nv⟩ := g.side c.right (g.root_child c) nu n.symm
  have d (z) (hz : z ∈ N.leaves) : z = x ∨ z = a ∨ N.Reaches v z := by
    rcases descendant_pair g.binary e c n hz
        (g.binary.reachable (N.leaf_nodes hz)) with p|p
    · exact Or.inl (g.descend f p hz)
    rcases descendant_pair g.binary j k (fun t => nv (t ▸ ha)) hz p with q|q
    · exact Or.inr (Or.inl (leaf_stop ha q).symm)
    exact Or.inr (Or.inr q)
  suffices ∃ y, N.leaves ⊆ {x,a,y} by
    obtain ⟨y,s⟩ := this
    exact (card_le_card s).trans (by
      have := card_insert_le x ({a,y} : Finset ℕ)
      have := card_insert_le a ({y} : Finset ℕ)
      rw [card_singleton] at this
      omega)
  by_cases eq : v = r
  · subst v
    refine ⟨x,fun z hz => ?_⟩
    rw [mem_insert,mem_insert,mem_singleton]
    exact (d z hz).imp id (fun o => o.imp id fun p => g.descend f p hz)
  obtain ⟨b,t,l,m,hb,nt⟩ := g.side k.right nv (k.nonroot g.binary.clean) eq
  have tr : t = r := by_contra fun ne => h ((long_iff g.binary.clean).mpr
    ⟨_,_,_,_,_,e,c,k,m,strict_of_ne (g.flow m.right nt) ne⟩)
  subst t
  refine ⟨b,fun z hz => ?_⟩
  rw [mem_insert,mem_insert,mem_singleton]
  rcases d z hz with q|q|p
  · exact Or.inl q
  · exact Or.inr (Or.inl q)
  rcases descendant_pair g.binary l m (fun t => nt (t ▸ hb)) hz p with q|q
  · exact Or.inr (Or.inr (leaf_stop hb q).symm)
  exact Or.inl (g.descend f q hz)

lemma long_cherry (_e : N.E N.root r) (n : v ≠ N.root)
    (k : N.PickAt (x,y) (v,r)) :
    {x,y} ∈ N.hierarchy (N.trim (N.root,r)).arcs N.leaves := by
  have a : x ∈ N.leaves := k.first
  have b : y ∈ N.leaves := k.second
  obtain ⟨_,fx,fy,fr⟩ := g.first k
  change N.E v r at fr
  change N.E r x at fx
  change N.E v y at fy
  have e₁ : (N.trim (N.root,r)).E v r := trim_edge.mpr ⟨fun t => n t.1,fr⟩
  have e₂ : (N.trim (N.root,r)).E v y := trim_edge.mpr ⟨fun t => n t.1,fy⟩
  have e₃ : (N.trim (N.root,r)).E r x := trim_edge.mpr ⟨fun t => g.nonroot t.1,fx⟩
  rw [hierarchy,mem_erase,mem_image]
  refine ⟨by simp,v,fr.left,?_⟩
  ext z
  rw [mem_filter,mem_insert,mem_singleton]
  constructor
  · rintro ⟨hz,p⟩
    have sub : N.Reaches v z := ReflTransGen.mono (show
        (N.trim (N.root,r)).E ≤ N.E from fun _ _ t => (trim_edge.mp t).2) _ _ p
    rcases descendant_pair g.binary fr fy (fun q => g.hybrid_open (q.symm ▸ b)) hz sub with p|p
    · exact Or.inl (g.descend fx p hz)
    exact Or.inr (leaf_stop b p).symm
  rintro (rfl|rfl)
  · exact ⟨a,e₁.desc.trans e₃.desc⟩
  exact ⟨b,e₂.desc⟩

lemma keep (k : N.PickAt p (v,r)) (t : T.Tree) (d : T.leaves ⊆ N.leaves)
    (f : N.hierarchy (N.trim (v,r)).arcs T.leaves = T.deck T.leaves) :
    CommonSurvives N T := by
  have sub : (T.pick p).leaves ⊆ (N.pick p).leaves := by
    rw [g.ret_leaves k]
    exact (t.1.pick_subset p).trans d
  have m : (N.pick p).Restricts (T.pick p) := by
    refine ⟨g.after k,t.pick p,sub,?_⟩
    rw [t.pick_deck p Subset.rfl]
    exact deck_restrict (by rw [← g.ret_leaves k] at d;exact d.trans (leaf_nodes _))
      T.leaf_nodes (t.1.pick_subset p) ((g.after_deck k d).trans f)
  obtain ⟨S,s,q,w⟩ := m.common
  exact ⟨p::S,s.cons g.binary k.changes,q,w⟩

lemma short (h : ¬LongShortcut N) (d : N.Displays T) : CommonSurvives N T := by
  obtain ⟨t,sub,A,s,eq⟩ := d
  obtain ⟨v,e,rfl⟩ := g.cut_of_switch s
  obtain ⟨x,_,f⟩ := g.child
  by_cases n : v = N.root
  · subst v
    obtain ⟨w,n,q⟩ := other_parent (mem_ret.mp g.hybrid).2 e
    obtain ⟨y,_,_,k⟩ := g.ordinary q n.symm f
    let p := (x,y)
    have limit : (T.pick p).leaves.card ≤ 2 := by
      have l := g.bounded e h
      have c := card_le_card sub
      by_cases sz : T.leaves.card ≤ 2
      · exact (card_le_card (t.1.pick_subset p)).trans sz
      have all := eq_of_subset_of_card_le sub (by omega)
      have pair := g.long_cherry e n.symm k
      rw [all] at eq
      rw [eq] at pair
      have ne := (t.changes p).mpr ⟨k.ne,by rw [all];exact pair⟩
      rw [t.drop_iff ne,card_erase_of_mem (show p.1 ∈ T.leaves by rw [all];exact k.first)]
      omega
    have m := small_restricts (g.after k) (t.pick p)
      (by rw [g.ret_leaves k];exact (t.1.pick_subset p).trans sub) limit
    obtain ⟨I,i,a,b⟩ := m.common
    exact ⟨p::I,i.cons g.binary k.changes,a,b⟩
  obtain ⟨_,_,_,k⟩ := g.ordinary e n f
  exact g.keep k t sub eq

end Gall

end
end Network
end LevelOneCover
